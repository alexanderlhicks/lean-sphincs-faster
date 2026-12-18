module

public import Proof.MultiUser.Reduction.Game
public import Proof.MultiUser.Reduction.Layout
public import Proof.MultiUser.Unified.Replay
public import Proof.Scheme.Correctness

@[expose] public section

/-!
# A key under a hash function that answers its nodes by labels

Let a function `H` of the unified oracle answer the input of every node of user `u` by the node's
label (`KeyLabelled H T u`). Then the algorithms of key generation and of the signer, run with the
parameter and the seed of `u`, return values that are parts of the labels, and they query inputs of
nodes of `u` only. `Reads H I oa v` says both: under `H` the algorithm `oa` has the value `v`, and
every input that it queries is in `I`.

The values are described by atoms (`Reduction/Nodes.lean`): `atomVal lab a` is the part that the
atom `a` names (zero for the atom of no node). Beyond the atoms of the payloads, the kept nodes that
`treeNodes` stores (`keptAtom`), the authentication path of a layer (`pathAtom`), the search of the
counter of a WOTS+C key (`encSearch`), a layer's signature (`layerOf`), the FORS opening
(`openingOf`) and the tail of a signature (`tailOf`) are functions of the parts.

The per-algorithm lemmas are `reads_*`, bottom-up: the derivations of secrets, the chains, the
WOTS+C public keys, the tree nodes (`reads_treeNode`, `reads_treeNodes`), the surrogates and the
spine, the FORS secrets, nodes, roots, keys and openings, the message of a key, the encoding and the
search of a counter (`reads_otsSignFrom`), and the paths.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete

variable [Params] {α β : Type}

/-! ## Values and queried inputs -/

/-- Under `H` the algorithm has the value `v`, and every input that it queries is in `I`. -/
def Reads (H : HashFun) (I : Set D) (oa : OracleComp SchemeHashSpec α) (v : α) : Prop :=
  evalH H oa = v ∧ ∀ x ∈ logH H oa, x ∈ I

/-! ## The values of atoms -/

/-- The value of an atom: the part that it names, or zero. -/
def atomVal (lab : Ix → Tag → Digest) : Atom Ix → Digest
  | .part i t => lab i t
  | .const _ => 0

/-! ## The WOTS+C key on the path of an index -/

theorem treeIndexAt_lt (index : Index) (lay : Layer) :
    (treeIndexAt index lay).val < 2 ^ treeBits lay := by
  have hle := heightBelow_add_layerHeight_le lay
  show index.val / 2 ^ (heightBelow lay + layerHeight lay) < 2 ^ treeBits lay
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), treeBits, ← pow_add, Nat.sub_add_cancel hle]
  exact index.isLt

theorem leafIndexAt_lt (index : Index) (lay : Layer) :
    (leafIndexAt index lay).val < 2 ^ layerHeight lay :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The WOTS+C key of layer `lay` on the path of an index. -/
def keyOn (index : Index) (lay : Layer) : KeyAt :=
  ⟨lay, ⟨(treeIndexAt index lay).val, treeIndexAt_lt index lay⟩,
    ⟨(leafIndexAt index lay).val, leafIndexAt_lt index lay⟩⟩

theorem keyOn_treeIx (index : Index) (lay : Layer) :
    (keyOn index lay).treeIx = treeIndexAt index lay := Fin.ext rfl

theorem keyOn_leafIx (index : Index) (lay : Layer) :
    (keyOn index lay).leafIx = leafIndexAt index lay := Fin.ext rfl

/-! ## The values that the signer reads -/

/-- The node that `treeNodes` stores at height `z` and index `i`, when it computes node `n` at
height `level` of tree `tree` of layer `lay`: the same recursion as `Seeded.treeNodes`. -/
def keptAtom (lay : Layer) (tree : ℕ) : ℕ → ℕ → ℕ → ℕ → Atom Ix
  | 0, n, _, _ => nodeAtom lay tree 0 n
  | level + 1, n, z, i =>
    if z = level + 1 then nodeAtom lay tree (level + 1) n
    else if i / 2 ^ (level - z) = 2 * n then keptAtom lay tree level (2 * n) z i
    else keptAtom lay tree level (2 * n + 1) z i

/-- The sibling at a level of the authentication path of the WOTS+C key of layer `lay` on the path
of an index: at the top layer the stored kept node below the kept height and the surrogate of the
level above; at the other layers the node of the tree. -/
def pathAtom (index : Index) (lay : Layer) (level : ℕ) : Atom Ix :=
  if lay.val = 0 then
    if level < keptHeight topLayer then
      keptAtom topLayer 0 (keptHeight topLayer) 0 level
        (Nat.xor ((leafIndexAt index lay).val / 2 ^ level) 1)
    else secAtom (.inl .sur) (level - keptHeight topLayer)
  else
    nodeAtom lay (treeIndexAt index lay).val level
      (Nat.xor ((leafIndexAt index lay).val / 2 ^ level) 1)

/-- The search of the counter of a WOTS+C key: the first of `attempts` counters from `counter` whose
encoding is valid, with its digits. -/
def encSearch (lab : Ix → Tag → Digest) (key : KeyAt) : ℕ → ℕ → Option (Counter × Encoding)
  | 0, _ => none
  | attempts + 1, counter =>
    if validLo (lab (.inl (.enc key (BitVec.ofNat counterBits counter))) .lo) then
      some (BitVec.ofNat counterBits counter,
        digitsOfLo (lab (.inl (.enc key (BitVec.ofNat counterBits counter))) .lo))
    else encSearch lab key attempts (counter + 1)

/-- The signature of layer `lay` on the path of an index, once its counter and digits are found:
the chains at the digits, and the path. -/
def layerOf (lab : Ix → Tag → Digest) (index : Index) (lay : Layer)
    (found : Counter × Encoding) : LayerSignature lay where
  counter := found.1
  chainValues := fun i => atomVal lab (chainAtom (keyOn index lay) i (found.2 i).val)
  path := fun level => atomVal lab (pathAtom index lay level.val)

/-- The FORS opening of a selection at an index: per tree the secret of the selected leaf and its
authentication path. -/
def openingOf (lab : Ix → Tag → Digest) (index : Index) (sel : Sel) : FTree → TreeOpening :=
  fun κ => ⟨atomVal lab (secAtom (.inr (.fsec index κ)) (sel κ).val),
    fun level => atomVal lab (fnodeAtom index κ level.val (Nat.xor ((sel κ).val / 2 ^ level.val) 1))⟩

/-- The tail of a signature at an index with a selection: the opening and the layers, if the
counter of every layer is found. -/
def tailOf (lab : Ix → Tag → Digest) (index : Index) (sel : Sel) : Tail :=
  (Completeness.allSome fun lay : Layer =>
      encSearch lab (keyOn index lay) encodingAttemptLimit 0).map fun found =>
    (openingOf lab index sel, fun lay => layerOf lab index lay (found lay))

/-! ## A labelled key -/

variable {N : ℕ}

/-- The inputs of the nodes of a user. -/
def userInputs (T : Table N) (u : Fin N) : Set D := Set.range fun b => build T (u, b)

/-- `H` answers the input of every node of user `u` by its label. -/
def KeyLabelled (H : HashFun) (T : Table N) (u : Fin N) : Prop :=
  ∀ b, H (build T (u, b)) = label T (u, b)

/-- The surrogates of the top layer read from the answer of their derivation, as `surrogates`
returns them. -/
def surOf (y : Rng) : ℕ → Digest :=
  if keptHeight topLayer < layerHeight topLayer then
    fun level => secretOf (level - keptHeight topLayer) (shakePrefix .surrogates y.2)
  else fun _ => 0

/-! ## Collecting optional values -/

omit [Params] in
theorem allSome_some {size : ℕ} {α : Fin size → Type} (w : (i : Fin size) → α i) :
    (Completeness.allSome fun i => some (w i)) = some w := by
  simp [Completeness.allSome]

omit [Params] in
theorem allSome_succ {size : ℕ} {α : Fin (size + 1) → Type}
    (v : (i : Fin (size + 1)) → Option (α i)) :
    Completeness.allSome v =
      match v 0, Completeness.allSome (α := fun i => α i.succ) fun i => v i.succ with
      | some first, some rest => some (Fin.cases first rest)
      | _, _ => none := by
  rcases h0 : v 0 with _ | first
  · unfold Completeness.allSome
    rw [dite_eq_right (fun h => by simpa [h0] using h 0)]
  · rcases hr : Completeness.allSome (α := fun i => α i.succ) (fun i => v i.succ) with _ | rest
    · unfold Completeness.allSome at hr ⊢
      have hn : ¬ ∀ i : Fin size, (v i.succ).isSome := fun h => by
        rw [dite_eq_left h] at hr; simp at hr
      rw [dite_eq_right (fun h => hn fun i => h i.succ)]
    · unfold Completeness.allSome at hr ⊢
      have hall : ∀ i : Fin size, (v i.succ).isSome := by
        by_contra hn
        rw [dite_eq_right hn] at hr
        simp at hr
      rw [dite_eq_left hall] at hr
      have hall' : ∀ i : Fin (size + 1), (v i).isSome := fun i =>
        Fin.cases (by simp [h0]) (fun j => hall j) i
      rw [dite_eq_left hall']
      simp only [Option.some.injEq] at hr ⊢
      subst hr
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      simp [h0]

/-! ## `Reads`, step by step -/

section Reads

variable {H : HashFun} {I : Set D}

theorem Reads.pure (a : α) : Reads H I (pure a : OracleComp SchemeHashSpec α) a :=
  ⟨evalH_pure H a, fun x hx => by simp at hx⟩

theorem Reads.bind {oa : OracleComp SchemeHashSpec α} {f : α → OracleComp SchemeHashSpec β}
    {a : α} {b : β} (hx : Reads H I oa a) (hf : Reads H I (f a) b) : Reads H I (oa >>= f) b := by
  refine ⟨by rw [evalH_bind, hx.1, hf.1], fun x hxl => ?_⟩
  rw [logH_bind, List.mem_append, hx.1] at hxl
  rcases hxl with h | h
  · exact hx.2 x h
  · exact hf.2 x h

theorem Reads.map {oa : OracleComp SchemeHashSpec α} {a : α} (f : α → β) (hx : Reads H I oa a) :
    Reads H I (f <$> oa) (f a) :=
  ⟨by rw [evalH_map, hx.1], fun x hxl => hx.2 x (by rwa [logH_map] at hxl)⟩

theorem Reads.congr {oa : OracleComp SchemeHashSpec α} {a b : α} (hx : Reads H I oa a)
    (h : a = b) : Reads H I oa b :=
  h ▸ hx

theorem Reads.mono {oa : OracleComp SchemeHashSpec α} {a : α} {I' : Set D} (hx : Reads H I oa a)
    (h : I ⊆ I') : Reads H I' oa a :=
  ⟨hx.1, fun x hxl => h (hx.2 x hxl)⟩

theorem oracleHash_eq_query (x : HashInput) :
    (oracleHash x : OracleComp SchemeHashSpec HashOutput) =
      liftM (SchemeHashSpec.query (.inl x)) >>= fun y => pure y := by
  rw [bind_pure]
  rfl

theorem deriveSecrets_eq_query (read : ShakeRead) (P : PublicParameter) (dom : KeygenDomain)
    (s : MasterSeed) :
    (deriveSecrets read P dom s : OracleComp SchemeHashSpec ShakeOutput) =
      liftM (SchemeHashSpec.query (.inr (keygenHashInput P dom s, read))) >>= fun y => pure y := by
  rw [bind_pure]
  rfl

/-- A Keccak-256 call. -/
theorem Reads.keccak {x : HashInput} (h : .inl x ∈ I) :
    Reads H I (oracleHash x : OracleComp SchemeHashSpec HashOutput) (H (.inl x)).1 :=
  ⟨rfl, fun y hy => by
    have : logH H (oracleHash x : OracleComp SchemeHashSpec HashOutput) = [.inl x] := by
      rw [oracleHash_eq_query, logH_query_bind, logH_pure]
      rfl
    rw [this, List.mem_singleton] at hy
    exact hy ▸ h⟩

/-- A SHAKE256 derivation. -/
theorem Reads.derive {read : ShakeRead} {P : PublicParameter} {dom : KeygenDomain}
    {s : MasterSeed} (h : .inr (keygenHashInput P dom s) ∈ I) :
    Reads H I (deriveSecrets read P dom s : OracleComp SchemeHashSpec ShakeOutput)
      (shakePrefix read (H (.inr (keygenHashInput P dom s))).2) :=
  ⟨rfl, fun y hy => by
    have : logH H (deriveSecrets read P dom s : OracleComp SchemeHashSpec ShakeOutput) =
      [.inr (keygenHashInput P dom s)] := by
      rw [deriveSecrets_eq_query, logH_query_bind, logH_pure]
      rfl
    rw [this, List.mem_singleton] at hy
    exact hy ▸ h⟩

theorem Reads.sequenceFin {size : ℕ} {f : Fin size → OracleComp SchemeHashSpec α}
    {v : Fin size → α} (h : ∀ i, Reads H I (f i) (v i)) : Reads H I (sequenceFin f) v := by
  induction size with
  | zero =>
    rw [Concrete.sequenceFin]
    exact (Reads.pure _).congr (funext fun i => i.elim0)
  | succ size ih =>
    rw [Concrete.sequenceFin]
    refine Reads.bind (h 0) (Reads.bind (ih fun i => h i.succ) ?_)
    exact (Reads.pure _).congr (funext fun i => Fin.cases rfl (fun _ => rfl) i)

theorem Reads.sequenceDep : ∀ {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → OracleComp SchemeHashSpec (Option (α i))}
    {v : (i : Fin size) → Option (α i)}, (∀ i, Reads H I (f i) (v i)) →
    Reads H I (sequenceDep f) (Completeness.allSome v)
  | 0, α, f, v, _ => by
    rw [Concrete.sequenceDep]
    refine (Reads.pure _).congr ?_
    unfold Completeness.allSome
    rw [dite_eq_left (fun i => i.elim0)]
    exact congrArg some (funext fun i => i.elim0)
  | size + 1, α, f, v, h => by
    rw [Concrete.sequenceDep]
    refine Reads.bind (h 0) ?_
    rw [allSome_succ]
    rcases v 0 with _ | first
    · exact Reads.pure _
    · refine Reads.bind (Reads.sequenceDep (α := fun i => α i.succ) fun i => h i.succ) ?_
      rcases Completeness.allSome (α := fun i => α i.succ) (fun i => v i.succ) with _ | rest
      · exact Reads.pure _
      · exact Reads.pure _

end Reads

/-! ## Atoms that stand for values -/

/-- An atom that stands for a value: a part, or the atom of no node (`n` zero bytes). -/
def Atom.IsValue (atom : Atom Ix) : Prop := (∃ i t, atom = .part i t) ∨ atom = noAtom

omit [Params] in
theorem bytesLE_zero' (n : ℕ) : bytesLE n 0 = List.replicate n 0 := by
  unfold bytesLE
  rw [← List.ofFn_const]
  refine congrArg List.ofFn (funext fun k => ?_)
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp

theorem bytesLE_zero : bytesLE hashBytes (0 : Digest) = List.replicate hashBytes 0 :=
  bytesLE_zero' hashBytes

theorem Atom.eval_of_isValue {atom : Atom Ix} (h : atom.IsValue) (lab : Ix → Tag → Digest) :
    atom.eval lab = bytesLE hashBytes (atomVal lab atom) := by
  rcases h with ⟨i, t, rfl⟩ | rfl
  · rfl
  · exact bytesLE_zero.symm

theorem isValue_loAtom (i : Ix) : (loAtom i).IsValue := Or.inl ⟨_, _, rfl⟩

theorem isValue_secAtom (i : Ix) (n : ℕ) : (secAtom i n).IsValue := by
  unfold secAtom
  split
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr rfl

theorem isValue_chainAtom (key : KeyAt) (c : ChainIndex) (pos : ℕ) :
    (chainAtom key c pos).IsValue := by
  cases pos with
  | zero => exact isValue_secAtom _ _
  | succ pos =>
    simp only [chainAtom]
    split
    · exact isValue_loAtom _
    · exact Or.inr rfl

theorem isValue_nodeAtom (lay : Layer) (tree height n : ℕ) : (nodeAtom lay tree height n).IsValue := by
  cases height with
  | zero =>
    simp only [nodeAtom, leafAtom]
    split
    · exact isValue_loAtom _
    · exact Or.inr rfl
  | succ z =>
    simp only [nodeAtom]
    split
    · exact isValue_loAtom _
    · exact Or.inr rfl

theorem isValue_spineAtom (s : ℕ) : (spineAtom s).IsValue := by
  cases s with
  | zero => exact isValue_nodeAtom _ _ _ _
  | succ s =>
    simp only [spineAtom]
    split
    · exact isValue_loAtom _
    · exact Or.inr rfl

theorem isValue_fnodeAtom (idx : Index) (κ : FTree) (height n : ℕ) :
    (fnodeAtom idx κ height n).IsValue := by
  cases height <;> simp only [fnodeAtom] <;> split <;>
    first | exact isValue_loAtom _ | exact Or.inr rfl

theorem isValue_messageAtom (key : KeyAt) : (messageAtom key).IsValue := by
  unfold messageAtom
  split
  · exact isValue_nodeAtom _ _ _ _
  · exact isValue_loAtom _

theorem payOf_singleton (atom : Atom Ix) (lab : Ix → Tag → Digest) :
    payOf [atom] lab = atom.eval lab := by
  rw [payOf_cons, payOf_nil, List.append_nil]

theorem payOf_pair (a b : Atom Ix) (lab : Ix → Tag → Digest) :
    payOf [a, b] lab = a.eval lab ++ b.eval lab := by
  rw [payOf_cons, payOf_singleton]

theorem payOf_ofFn {n : ℕ} (f : Fin n → Atom Ix) (hf : ∀ i, (f i).IsValue)
    (lab : Ix → Tag → Digest) :
    payOf (List.ofFn f) lab = (List.ofFn fun i => atomVal lab (f i)).flatMap (bytesLE hashBytes) := by
  unfold payOf
  simp only [List.flatMap, List.map_ofFn]
  refine congrArg List.flatten ((congrArg List.ofFn (funext fun i => Atom.eval_of_isValue (hf i) lab)).trans ?_)
  exact (List.map_ofFn (α := BitVec (8 * hashBytes)) (f := fun i => atomVal lab (f i))
    (g := bytesLE hashBytes)).symm

theorem atomVal_loAtom (lab : Ix → Tag → Digest) (i : Ix) : atomVal lab (loAtom i) = lab i .lo := rfl

/-! ## A labelled key -/

section Key

variable {H : HashFun} {T : Table N} {u : Fin N}

theorem userInputs_subset (T : Table N) (u : Fin N) : userInputs T u ⊆ Set.range (build T) := by
  rintro x ⟨b, rfl⟩
  exact ⟨(u, b), rfl⟩

variable (hH : KeyLabelled H T u)
include hH

/-- The Keccak-256 call of a node of the key: its label. -/
theorem reads_hashNode {i : Ix} {dom : HashDomain} (hs : i.site = .tweak dom) {payload : HashInput}
    (hp : payOf i.atoms (lab T u) = payload) :
    Reads H (userInputs T u)
      (oracleHash (tweakableHashInput (param T u) dom payload) : OracleComp SchemeHashSpec HashOutput)
      (label T (ixNode u i)).1 := by
  subst hp
  have hin := build_tweak T u hs
  have h := Reads.keccak (H := H) (I := userInputs T u) ⟨.inr (.inl i), hin⟩
  rw [← hin, hH] at h
  exact h

/-- The tweakable hash of a node of the key: the first `n` bytes of its label. -/
theorem reads_tweak {i : Ix} {dom : HashDomain} (hs : i.site = .tweak dom) {payload : HashInput}
    (hp : payOf i.atoms (lab T u) = payload) :
    Reads H (userInputs T u) (tweakableHash (param T u) dom payload : OracleComp SchemeHashSpec Digest)
      (lab T u i .lo) := by
  unfold tweakableHash
  refine Reads.bind (reads_hashNode hH hs hp) ?_
  exact (Reads.pure _).congr (truncateHash_label T (b := ixNode u i) (Ix.kind_of_tweak hs))

/-- The derivation of a node of the key: its label, read to some length. -/
theorem reads_derive {i : Ix} {read' : ShakeRead} {dom : KeygenDomain}
    (hs : i.site = .derive read' dom) (read : ShakeRead) :
    Reads H (userInputs T u)
      (deriveSecrets read (param T u) dom (seed T u) : OracleComp SchemeHashSpec ShakeOutput)
      (shakePrefix read (label T (ixNode u i)).2) := by
  have hin := build_derive T u hs
  have h := Reads.derive (H := H) (I := userInputs T u) (read := read) ⟨.inr (.inl i), hin⟩
  rw [← hin, hH] at h
  exact h

/-! ### WOTS+C keys -/

omit hH in
theorem atomVal_chainAtom_zero (key : KeyAt) (c : ChainIndex) :
    atomVal (lab T u) (chainAtom key c 0) =
      secretOf c.val (label T (ixNode u (.inl (.wsec key)))).2 := by
  simp only [chainAtom, secAtom_eq (chain_lt_shakeSlots c)]
  exact (secretOf_label T (b := ixNode u (.inl (.wsec key))) rfl _).symm

/-- The chain starts of a key. -/
theorem reads_otsSecrets (key : KeyAt) :
    Reads H (userInputs T u)
      (Seeded.otsSecrets (param T u) key.lay key.treeIx key.leafIx (seed T u) :
        OracleComp SchemeHashSpec _)
      (fun c => atomVal (lab T u) (chainAtom key c 0)) := by
  unfold Seeded.otsSecrets
  refine Reads.bind (reads_derive hH (i := .inl (.wsec key)) rfl .chains) ?_
  refine (Reads.pure _).congr (funext fun c => ?_)
  rw [atomVal_chainAtom_zero, secretOf_shakePrefix_chains]

/-- A walk along a chain of a key, from the value at a position. -/
theorem reads_chainWalk (key : KeyAt) (c : ChainIndex) : ∀ (steps start : ℕ),
    start + steps ≤ chainLength - 1 →
    Reads H (userInputs T u)
      (chainWalk (param T u) key.lay key.treeIx key.leafIx c start steps
        (atomVal (lab T u) (chainAtom key c start)) : OracleComp SchemeHashSpec Digest)
      (atomVal (lab T u) (chainAtom key c (start + steps)))
  | 0, start, _ => Reads.pure _
  | steps + 1, start, h => by
    have hlt : start + steps < chainLength - 1 := by omega
    simp only [chainWalk]
    refine Reads.bind (reads_chainWalk key c steps start (by omega)) ?_
    rw [dite_eq_left hlt]
    refine (reads_tweak hH (i := .inl (.step key c ⟨start + steps, hlt⟩)) rfl ?_).congr ?_
    · change payOf [chainAtom key c (start + steps)] (lab T u) = _
      rw [payOf_singleton, Atom.eval_of_isValue (isValue_chainAtom key c _)]
    · rw [show start + (steps + 1) = start + steps + 1 by omega]
      simp only [chainAtom, dite_eq_left hlt]
      rfl

/-- The chain ends of a key. -/
theorem reads_oneTimePublicKey (key : KeyAt) :
    Reads H (userInputs T u)
      (Seeded.oneTimePublicKey (param T u) key.lay key.treeIx key.leafIx (seed T u) :
        OracleComp SchemeHashSpec _)
      (fun c => atomVal (lab T u) (chainAtom key c (chainLength - 1))) := by
  unfold Seeded.oneTimePublicKey
  refine Reads.bind (reads_otsSecrets hH key) (Reads.sequenceFin fun c => ?_)
  have := reads_chainWalk hH key c (chainLength - 1) 0 (by omega)
  rwa [Nat.zero_add] at this

/-- The leaf of a key: the WOTS+C public key, the hash of its chain ends. -/
theorem reads_leafHash (key : KeyAt) :
    Reads H (userInputs T u)
      (leafHash (param T u) key.lay key.treeIx key.leafIx
        (fun c => atomVal (lab T u) (chainAtom key c (chainLength - 1))) :
        OracleComp SchemeHashSpec Digest)
      (lab T u (.inl (.wpk key)) .lo) :=
  reads_tweak hH rfl (payOf_ofFn _ (fun c => isValue_chainAtom key c _) _)

/-- A leaf of a tree, from its index. -/
theorem reads_leaf (key : KeyAt) (tree : TreeIndex) (leaf : LeafIndex) (htree : tree = key.treeIx)
    (hleaf : leaf = key.leafIx) :
    Reads H (userInputs T u)
      (do
        let endpoints ← Seeded.oneTimePublicKey (param T u) key.lay tree leaf (seed T u)
        leafHash (param T u) key.lay tree leaf endpoints : OracleComp SchemeHashSpec Digest)
      (lab T u (.inl (.wpk key)) .lo) := by
  subst htree hleaf
  exact Reads.bind (reads_oneTimePublicKey hH key) (reads_leafHash hH key)

/-! ### Trees -/

omit hH in
theorem leafOfNat_eq {n : ℕ} {lay : Layer} (hn : n < 2 ^ layerHeight lay) :
    leafOfNat n = ⟨n, hn.trans_le (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (hn.trans_le (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))))

omit hH in
theorem child_lt {lay : Layer} {level n : ℕ} (hlevel : level + 1 ≤ keptHeight lay)
    (hn : n < 2 ^ (layerHeight lay - (level + 1))) :
    2 * n + 1 < 2 ^ (layerHeight lay - level) :=
  Security.child_index_bound (hlevel.trans (keptHeight_le_layerHeight lay)) hn

omit hH in
theorem atomVal_nodeAtom_succ {lay : Layer} {tree : ℕ} {level n : ℕ}
    (h : tree < 2 ^ treeBits lay ∧ level < keptHeight lay ∧ n < 2 ^ (layerHeight lay - (level + 1))) :
    atomVal (lab T u) (nodeAtom lay tree (level + 1) n) =
      lab T u (.inl (.node lay ⟨tree, h.1⟩ ⟨level, h.2.1⟩ ⟨n, h.2.2⟩)) .lo := by
  simp only [nodeAtom, dite_eq_left h]
  rfl

/-- A node of a tree, up to the kept height of its layer. -/
theorem reads_treeNode {lay : Layer} {tree : TreeIndex} (htree : tree.val < 2 ^ treeBits lay) :
    ∀ (level n : ℕ), level ≤ keptHeight lay → n < 2 ^ (layerHeight lay - level) →
    Reads H (userInputs T u)
      (Seeded.treeNode (param T u) lay tree (seed T u) level n : OracleComp SchemeHashSpec Digest)
      (atomVal (lab T u) (nodeAtom lay tree.val level n))
  | 0, n, _, hn => by
    have hn' : n < 2 ^ layerHeight lay := by simpa using hn
    have h : tree.val < 2 ^ treeBits lay ∧ n < 2 ^ layerHeight lay := ⟨htree, hn'⟩
    simp only [Seeded.treeNode]
    refine (reads_leaf hH ⟨lay, ⟨tree.val, htree⟩, ⟨n, hn'⟩⟩ tree (leafOfNat n) rfl
      (leafOfNat_eq hn')).congr ?_
    simp only [nodeAtom, leafAtom, dite_eq_left h]
    rfl
  | level + 1, n, hlevel, hn => by
    have h : tree.val < 2 ^ treeBits lay ∧ level < keptHeight lay ∧
        n < 2 ^ (layerHeight lay - (level + 1)) := ⟨htree, by omega, hn⟩
    have hc := child_lt hlevel hn
    simp only [Seeded.treeNode]
    refine Reads.bind (reads_treeNode htree level (2 * n) (by omega) (by omega)) ?_
    refine Reads.bind (reads_treeNode htree level (2 * n + 1) (by omega) hc) ?_
    rw [atomVal_nodeAtom_succ h]
    refine reads_tweak hH (i := .inl (.node lay ⟨tree.val, htree⟩ ⟨level, h.2.1⟩ ⟨n, hn⟩)) rfl ?_
    change payOf [_, _] (lab T u) = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
      Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _)]
    rfl

/-- A node of a tree with the nodes under it, as `treeNodes` stores them. -/
theorem reads_treeNodes {lay : Layer} {tree : TreeIndex} (htree : tree.val < 2 ^ treeBits lay) :
    ∀ (level n : ℕ), level ≤ keptHeight lay → n < 2 ^ (layerHeight lay - level) →
    Reads H (userInputs T u)
      (Seeded.treeNodes (param T u) lay tree (seed T u) level n : OracleComp SchemeHashSpec _)
      (atomVal (lab T u) (nodeAtom lay tree.val level n),
        fun z i => atomVal (lab T u) (keptAtom lay tree.val level n z i))
  | 0, n, hlevel, hn => by
    simp only [Seeded.treeNodes]
    have h := reads_treeNode hH htree 0 n hlevel hn
    simp only [Seeded.treeNode] at h
    simp only [← bind_assoc]
    exact Reads.bind h ((Reads.pure _).congr rfl)
  | level + 1, n, hlevel, hn => by
    have h : tree.val < 2 ^ treeBits lay ∧ level < keptHeight lay ∧
        n < 2 ^ (layerHeight lay - (level + 1)) := ⟨htree, by omega, hn⟩
    have hc := child_lt hlevel hn
    simp only [Seeded.treeNodes]
    refine Reads.bind (reads_treeNodes htree level (2 * n) (by omega) (by omega)) ?_
    refine Reads.bind (reads_treeNodes htree level (2 * n + 1) (by omega) hc) ?_
    refine Reads.bind (reads_tweak hH (i := .inl (.node lay ⟨tree.val, htree⟩ ⟨level, h.2.1⟩ ⟨n, hn⟩))
      rfl ?_) ((Reads.pure _).congr ?_)
    · change payOf [_, _] (lab T u) = _
      rw [payOf_pair, Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
        Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _)]
      rfl
    · rw [← atomVal_nodeAtom_succ h]
      refine Prod.ext rfl (funext fun z => funext fun i => ?_)
      simp only [keptAtom]
      split_ifs <;> rfl

/-! ### Surrogates and spine -/

/-- The surrogates of a layer: read from the answer of their derivation if the layer is pruned, zero
otherwise. -/
theorem reads_surrogates (lay : Layer) :
    Reads H (userInputs T u)
      (Seeded.surrogates (param T u) (seed T u) lay : OracleComp SchemeHashSpec _)
      (if keptHeight lay < layerHeight lay then
        fun level => secretOf (level - keptHeight lay)
          (shakePrefix .surrogates (label T (ixNode u (.inl .sur))).2)
      else fun _ => 0) := by
  unfold Seeded.surrogates
  split
  · exact Reads.bind (reads_derive hH (i := .inl .sur) rfl .surrogates) (Reads.pure _)
  · exact Reads.pure _

omit hH in
theorem sur_count_le : layerHeight topLayer - keptHeight topLayer ≤ totalHeight - subtreeHeight := by
  have h1 : layerHeight topLayer = totalHeight - lowerHeight * (numLayers - 1) := by
    unfold layerHeight maxLayerHeight
    simp [topLayer]
  have h2 : keptHeight topLayer = subtreeHeight - lowerHeight * (numLayers - 1) := by
    unfold keptHeight heightBelow
    simp [topLayer]
  rw [h1, h2]
  omega

omit hH in
/-- The surrogate of a level of the top layer above the kept height: a secret of the derivation of
the surrogates. -/
theorem surOf_label {level : ℕ} (h1 : keptHeight topLayer ≤ level)
    (h2 : level < layerHeight topLayer) :
    surOf (label T (ixNode u (.inl .sur))) level =
      atomVal (lab T u) (secAtom (.inl .sur) (level - keptHeight topLayer)) := by
  have hj : level - keptHeight topLayer < shakeSlots := by
    have := layerHeight_lt_shakeSlots topLayer
    omega
  unfold surOf
  rw [ite_eq_left (by omega)]
  rw [secretOf_shakePrefix_surrogates _ (by have := sur_count_le; omega), secAtom_eq hj]
  exact secretOf_label T (b := ixNode u (.inl .sur)) rfl ⟨_, hj⟩

/-- The spine of the top tree: node `0` at `steps` levels above the kept height. -/
theorem reads_spineNode {sibling : ℕ → Digest} {keptRoot : Digest}
    (hsib : ∀ s, s < layerHeight topLayer - keptHeight topLayer →
      sibling (keptHeight topLayer + s) = atomVal (lab T u) (secAtom (.inl .sur) s))
    (hroot : keptRoot = atomVal (lab T u) (spineAtom 0)) :
    ∀ steps, steps ≤ layerHeight topLayer - keptHeight topLayer →
    Reads H (userInputs T u)
      (Seeded.spineNode (param T u) topLayer rootTree sibling keptRoot steps :
        OracleComp SchemeHashSpec Digest)
      (atomVal (lab T u) (spineAtom steps))
  | 0, _ => by
    simp only [Seeded.spineNode]
    exact (Reads.pure _).congr hroot
  | s + 1, hs => by
    have hlt : s < layerHeight topLayer - keptHeight topLayer := by omega
    simp only [Seeded.spineNode]
    refine Reads.bind (reads_spineNode hsib hroot s (by omega)) ?_
    refine (reads_tweak hH (i := .inl (.spine ⟨s, hlt⟩)) rfl ?_).congr ?_
    · change payOf [_, _] (lab T u) = _
      rw [payOf_pair, Atom.eval_of_isValue (isValue_spineAtom _),
        Atom.eval_of_isValue (isValue_secAtom _ _), ← hsib s hlt]
      rfl
    · simp only [spineAtom, dite_eq_left hlt]
      rfl

/-- The root of a tree of a layer below the top: its node at the height of the layer. -/
theorem reads_treeRoot {lay : Layer} (hlay : lay.val ≠ 0) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) :
    Reads H (userInputs T u)
      (Seeded.treeRoot (param T u) lay tree (seed T u) : OracleComp SchemeHashSpec Digest)
      (atomVal (lab T u) (nodeAtom lay tree.val (layerHeight lay) 0)) := by
  have hk := keptHeight_of_ne_top hlay
  unfold Seeded.treeRoot
  refine Reads.bind (reads_surrogates hH lay) ?_
  refine Reads.bind (reads_treeNode hH htree (keptHeight lay) 0 le_rfl (Nat.two_pow_pos _)) ?_
  rw [hk, Nat.sub_self]
  exact Reads.pure _

/-! ### FORS -/

/-- The secrets of a FORS tree. -/
theorem reads_forsSecrets (index : Index) (κ : FTree) :
    Reads H (userInputs T u)
      (Seeded.forsSecrets (param T u) index κ (seed T u) : OracleComp SchemeHashSpec _)
      (fun leaf => atomVal (lab T u) (secAtom (.inr (.fsec index κ)) leaf.val)) := by
  unfold Seeded.forsSecrets
  refine Reads.bind (reads_derive hH (i := .inr (.fsec index κ)) rfl .leaves) ?_
  refine (Reads.pure _).congr (funext fun leaf => ?_)
  rw [secretOf_shakePrefix_leaves, secAtom_eq (leaf_lt_shakeSlots leaf)]
  exact secretOf_label T (b := ixNode u (.inr (.fsec index κ))) rfl ⟨_, _⟩

omit hH in
theorem fleaf_mod {node : ℕ} (h : node < 2 ^ forsHeight) :
    (⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : FLeaf) = ⟨node, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

/-- A node of a FORS tree over its secrets. -/
theorem reads_forsNode (index : Index) (κ : FTree) : ∀ (level node : ℕ), level ≤ forsHeight →
    node < 2 ^ (forsHeight - level) →
    Reads H (userInputs T u)
      (Seeded.forsNode (param T u) index κ
        (fun leaf => atomVal (lab T u) (secAtom (.inr (.fsec index κ)) leaf.val)) level node :
        OracleComp SchemeHashSpec Digest)
      (atomVal (lab T u) (fnodeAtom index κ level node))
  | 0, node, _, hn => by
    have hn' : node < 2 ^ forsHeight := by simpa using hn
    simp only [Seeded.forsNode]
    rw [fleaf_mod hn']
    refine (reads_tweak hH (i := .inr (.fleaf index κ ⟨node, hn'⟩)) rfl ?_).congr ?_
    · change payOf [_] (lab T u) = _
      rw [payOf_singleton, Atom.eval_of_isValue (isValue_secAtom _ _), Nat.mod_eq_of_lt hn']
    · simp only [fnodeAtom, dite_eq_left hn']
      rfl
  | level + 1, node, hlevel, hn => by
    have h : level < forsHeight ∧ node < 2 ^ (forsHeight - (level + 1)) := ⟨by omega, hn⟩
    have hc := Security.child_index_bound hlevel hn
    have hn' : node < 2 ^ forsHeight :=
      hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    simp only [Seeded.forsNode]
    refine Reads.bind (reads_forsNode index κ level (2 * node) (by omega) (by omega)) ?_
    refine Reads.bind (reads_forsNode index κ level (2 * node + 1) (by omega) hc) ?_
    rw [dite_eq_left h.1, fleaf_mod hn']
    refine (reads_tweak hH (i := .inr (.fnode index κ ⟨level, h.1⟩ ⟨node, hn⟩)) rfl ?_).congr ?_
    · change payOf [_, _] (lab T u) = _
      rw [payOf_pair, Atom.eval_of_isValue (isValue_fnodeAtom _ _ _ _),
        Atom.eval_of_isValue (isValue_fnodeAtom _ _ _ _)]
      rfl
    · simp only [fnodeAtom, dite_eq_left h]
      rfl

/-- The root of a FORS tree. -/
theorem reads_forsRoot (index : Index) (κ : FTree) :
    Reads H (userInputs T u)
      (Seeded.forsRoot (param T u) index κ (seed T u) : OracleComp SchemeHashSpec Digest)
      (atomVal (lab T u) (fnodeAtom index κ forsHeight 0)) := by
  unfold Seeded.forsRoot
  exact Reads.bind (reads_forsSecrets hH index κ)
    (reads_forsNode hH index κ forsHeight 0 le_rfl (by simp))

/-- The FORS key of an instance: the first `n` bytes of the answer of its `T_k` node. -/
theorem reads_forsKey (index : Index) :
    Reads H (userInputs T u)
      (Seeded.forsKey (param T u) index (seed T u) : OracleComp SchemeHashSpec Digest)
      (lab T u (.inr (.froots index)) .lo) := by
  unfold Seeded.forsKey forsRootsHash
  refine Reads.bind (Reads.sequenceFin fun κ => reads_forsRoot hH index κ) ?_
  exact reads_tweak hH rfl (payOf_ofFn _ (fun κ => isValue_fnodeAtom _ _ _ _) _)

omit [Params] hH in
theorem xor_lt {x k : ℕ} (hx : x < 2 ^ k) (hk : 1 ≤ k) : Nat.xor x 1 < 2 ^ k :=
  Nat.xor_lt_two_pow hx (Nat.one_lt_two_pow_iff.mpr (by omega))

omit hH in
theorem sibling_lt {leaf height level : ℕ} (hleaf : leaf < 2 ^ height) (hlevel : level < height) :
    Nat.xor (leaf / 2 ^ level) 1 < 2 ^ (height - level) := by
  refine xor_lt ?_ (by omega)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hlevel.le]
  exact hleaf

/-- The opening of a FORS tree at a leaf. -/
theorem reads_treeOpen (index : Index) (κ : FTree) (leaf : FLeaf) :
    Reads H (userInputs T u)
      (Seeded.treeOpen (param T u) index κ leaf (seed T u) : OracleComp SchemeHashSpec _)
      (openingOf (lab T u) index (fun _ => leaf) κ) := by
  unfold Seeded.treeOpen
  refine Reads.bind (reads_forsSecrets hH index κ)
    (Reads.bind (Reads.sequenceFin fun level => reads_forsNode hH index κ level.val _
      level.isLt.le (sibling_lt leaf.isLt level.isLt)) (Reads.pure _))

/-- The FORS opening of a selection. -/
theorem reads_forsOpen (index : Index) (sel : Sel) :
    Reads H (userInputs T u)
      (Seeded.forsOpen (param T u) index sel (seed T u) : OracleComp SchemeHashSpec _)
      (openingOf (lab T u) index sel) := by
  unfold Seeded.forsOpen
  exact Reads.sequenceFin fun κ => reads_treeOpen hH index κ (sel κ)

/-! ### Signing a layer -/

/-- What a WOTS+C key signs: the root of the tree below its leaf, or the FORS key of the instance
below its leaf at the bottom layer. -/
theorem reads_keyMessage (key : KeyAt) :
    Reads H (userInputs T u)
      (Seeded.keyMessage (param T u) (seed T u) key.lay key.treeIx key.leafIx :
        OracleComp SchemeHashSpec HashInput)
      (bytesLE hashBytes (atomVal (lab T u) (messageAtom key))) := by
  unfold Seeded.keyMessage messageAtom
  split
  · rename_i hbelow
    refine Reads.bind (reads_treeRoot hH (lay := ⟨key.lay.val + 1, hbelow⟩) (by simp)
      (childTree_lt key hbelow)) (Reads.pure _)
  · exact Reads.bind (reads_forsKey hH _) (Reads.pure _)

/-- The encoding of the message of a key under a counter. -/
theorem reads_encode (key : KeyAt) (c : Counter) :
    Reads H (userInputs T u)
      (encode (param T u) key.lay key.treeIx key.leafIx
        (bytesLE hashBytes (atomVal (lab T u) (messageAtom key))) c :
        OracleComp SchemeHashSpec (Option Encoding))
      (if validLo (lab T u (.inl (.enc key c)) .lo) then
        some (digitsOfLo (lab T u (.inl (.enc key c)) .lo)) else none) := by
  unfold encode
  refine Reads.bind (reads_hashNode hH (i := .inl (.enc key c)) rfl ?_) ?_
  · change payOf [_, _] (lab T u) = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_messageAtom key)]
    rfl
  · rw [decodeOutput_eq, truncateHash_label T (b := ixNode u (.inl (.enc key c))) rfl]
    exact Reads.pure _

/-- The search of the counter of a key, and the chains at the digits of the found encoding. -/
theorem reads_otsSignFrom (key : KeyAt) : ∀ attempts counter : ℕ,
    Reads H (userInputs T u)
      (Seeded.otsSignFrom (param T u) key.lay key.treeIx key.leafIx (seed T u)
        (bytesLE hashBytes (atomVal (lab T u) (messageAtom key))) attempts counter :
        OracleComp SchemeHashSpec _)
      ((encSearch (lab T u) key attempts counter).map fun found =>
        (found.1, fun c => atomVal (lab T u) (chainAtom key c (found.2 c).val)))
  | 0, _ => Reads.pure _
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom]
    refine Reads.bind (reads_encode hH key _) ?_
    simp only [encSearch]
    by_cases hv : validLo (lab T u (.inl (.enc key (BitVec.ofNat counterBits counter))) .lo)
    · simp only [hv, ↓reduceIte, Option.map_some]
      refine Reads.bind (reads_otsSecrets hH key) ?_
      refine Reads.bind (Reads.sequenceFin fun c => ?_) (Reads.pure _)
      have hd := (digitsOfLo (lab T u (.inl (.enc key (BitVec.ofNat counterBits counter))) .lo)
        c).isLt
      have := reads_chainWalk hH key c
        (digitsOfLo (lab T u (.inl (.enc key (BitVec.ofNat counterBits counter))) .lo) c).val 0
        (by omega)
      rwa [Nat.zero_add] at this
    · simp only [hv, ↓reduceIte]
      exact reads_otsSignFrom key attempts (counter + 1)

/-- The authentication path of a leaf of a tree of a layer below the top. -/
theorem reads_treePath {lay : Layer} (hlay : lay.val ≠ 0) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hleaf : leaf.val < 2 ^ layerHeight lay) :
    Reads H (userInputs T u)
      (Seeded.treePath (param T u) lay tree (seed T u) leaf : OracleComp SchemeHashSpec _)
      (fun level => atomVal (lab T u)
        (nodeAtom lay tree.val level.val (Nat.xor (leaf.val / 2 ^ level.val) 1))) := by
  have hk := keptHeight_of_ne_top hlay
  unfold Seeded.treePath
  refine Reads.bind (reads_surrogates hH lay) (Reads.sequenceFin fun level => ?_)
  rw [ite_eq_left (by rw [hk]; exact level.isLt)]
  exact reads_treeNode hH htree level.val _ (by rw [hk]; exact level.isLt.le)
    (sibling_lt hleaf level.isLt)

end Key

end leanSphincs.MultiUser.Core

end
