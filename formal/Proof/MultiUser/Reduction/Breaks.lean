module

public import Proof.MultiUser.Reduction.Invariant
public import Proof.MultiUser.Soundness.Events

@[expose] public section

/-!
# What a forgery breaks, by the nodes of the key

`Soundness/Events.lean` says what the verification of a forgery breaks (`Breaks`) in terms of the
algorithms of the key of a seed. Under a function that answers the nodes of user `u` of a table by
their labels (`KeyLabelled`), the key of the user's seed is the key of the table, and this file says
it in terms of the nodes of the user:

* an honest hash of the key is the input of a node that is not an encoding, whose payload is the
  honest payload, and its address aims at the first `n` bytes of the node (`honest_node`);
* the surrogate of a level is a secret of the derivation of the surrogates (`surrogateH_table`),
  and a node at an address off the spine has a part that is never public (`offSpine_not_pub`);
* a step of a chain below what the listed signatures open, and the secret of a FORS leaf that no
  listed signature opens, are inputs of nodes with a part that is not public, when every opened
  index and selection is that of the digest of a listed signature (`hiddenChain_not_pub`,
  `hiddenSecret_not_pub`);
* the encoding that a listed signature signs at a layer is the encoding of the key under the counter
  that the search of the key finds (`encoding_node`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim

variable [Params] {N : ℕ} {H : HashFun} {T : Table N} {u : Fin N}

/-- The input of a node of a user: the tweakable input with the user's parameter, the node's
address and its payload. -/
theorem input_of_node {i : Ix} {dom : HashDomain} (hs : i.site = .tweak dom) {payload : HashInput}
    (hp : payOf i.atoms (lab T u) = payload) :
    (.inl (tweakableHashInput (param T u) dom payload) : D) = build T (ixNode u i) := by
  rw [build_tweak T u hs, hp]

/-- The key on the path of an index at a layer is determined by its tree and its leaf. -/
theorem keyAt_eq_of_keyOn {index index' : Index} {lay : Layer}
    (h : keyOn index lay = keyOn index' lay) : keyAt index lay = keyAt index' lay := by
  have ht := congrArg (fun k : KeyAt => k.tree.val) h
  have hl := congrArg (fun k : KeyAt => k.leaf.val) h
  exact Prod.ext rfl (Prod.ext (Fin.ext ht) (Fin.ext hl))

section Labelled

variable (hH : KeyLabelled H T u)
include hH

/-! ## The key of the seed -/

theorem keyPairOf_table : keyPairOf H (seed T u) = (tablePublicKey T u, tableSecretKey T u) :=
  (reads_keygenFromSeed hH).1

/-- The public key of the seed of a user is the public key of the table. -/
theorem publicKeyOf_table : publicKeyOf H (seed T u) = tablePublicKey T u := by
  unfold publicKeyOf
  rw [keyPairOf_table hH]

/-- The secret key of the seed of a user is the secret key of the table. -/
theorem secretKeyOf_table : secretKeyOf H (seed T u) = tableSecretKey T u := by
  unfold secretKeyOf
  rw [keyPairOf_table hH]

/-! ## The honest values -/

/-- The value of a chain of a key at a position. -/
theorem chainValueH_table (index : Index) (lay : Layer) (c : ChainIndex) {pos : ℕ}
    (hpos : pos ≤ chainLength - 1) :
    chainValueH H (param T u) (seed T u) lay (treeIndexAt index lay) (leafIndexAt index lay) c pos =
      atomVal (lab T u) (chainAtom (keyOn index lay) c pos) := by
  have hs : otsSecretH H (param T u) (seed T u) lay (treeIndexAt index lay) (leafIndexAt index lay) =
      fun c => atomVal (lab T u) (chainAtom (keyOn index lay) c 0) :=
    (reads_otsSecrets hH (keyOn index lay)).1
  have h := (reads_chainWalk hH (keyOn index lay) c pos 0 (by omega)).1
  rw [Nat.zero_add] at h
  unfold chainValueH
  rw [hs]
  exact h

/-- A node of a tree up to the kept height of its layer. -/
theorem nodeH_table (index : Index) (lay : Layer) {level n : ℕ} (hlevel : level ≤ keptHeight lay)
    (hn : n < 2 ^ (layerHeight lay - level)) :
    nodeH H (param T u) (seed T u) lay (treeIndexAt index lay) level n =
      atomVal (lab T u) (nodeAtom lay (treeIndexAt index lay).val level n) :=
  (reads_treeNode hH (treeIndexAt_lt index lay) level n hlevel hn).1

/-- The surrogates of the top layer are read from the answer of their derivation. -/
theorem surrogateH_eq_surOf (level : ℕ) :
    surrogateH H (param T u) (seed T u) level = surOf (label T (ixNode u (.inl .sur))) level :=
  congrFun (reads_surrogates hH topLayer).1 level

/-- The surrogate of a level of the top tree at or above its kept part is a secret of the derivation
of the surrogates. -/
theorem surrogateH_table {level : ℕ} (h1 : keptHeight topLayer ≤ level)
    (h2 : level < layerHeight topLayer) :
    surrogateH H (param T u) (seed T u) level =
      atomVal (lab T u) (secAtom (.inl .sur) (level - keptHeight topLayer)) := by
  rw [surrogateH_eq_surOf hH, surOf_label h1 h2]

/-- A node of the spine of the top tree. -/
theorem spineH_table {steps : ℕ} (hsteps : steps ≤ layerHeight topLayer - keptHeight topLayer) :
    spineH H (param T u) (seed T u) steps = atomVal (lab T u) (spineAtom steps) := by
  unfold spineH
  refine (reads_spineNode hH (fun s hs => ?_) ?_ steps hsteps).1
  · have h := surrogateH_table hH (level := keptHeight topLayer + s) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact h
  · exact (reads_treeNode hH (tree := rootTree) (Nat.two_pow_pos _) (keptHeight topLayer) 0 le_rfl
      (Nat.two_pow_pos _)).1

/-- The secrets of a FORS tree. -/
theorem forsSecretH_table (index : Index) (κ : FTree) :
    forsSecretH H (param T u) (seed T u) index κ =
      fun leaf => atomVal (lab T u) (secAtom (.inr (.fsec index κ)) leaf.val) :=
  (reads_forsSecrets hH index κ).1

/-- A node of a FORS tree. -/
theorem forsNodeH_table (index : Index) (κ : FTree) {level n : ℕ} (hlevel : level ≤ forsHeight)
    (hn : n < 2 ^ (forsHeight - level)) :
    forsNodeH H (param T u) (seed T u) index κ level n =
      atomVal (lab T u) (fnodeAtom index κ level n) := by
  unfold forsNodeH
  rw [forsSecretH_table hH]
  exact (reads_forsNode hH index κ level n hlevel hn).1

/-- What a WOTS+C key signs. -/
theorem keyMessageH_table (key : KeyAt) :
    keyMessageH H (param T u) (seed T u) key.lay key.treeIx key.leafIx =
      bytesLE hashBytes (atomVal (lab T u) (messageAtom key)) :=
  (reads_keyMessage hH key).1

/-- The encoding of the message of a key under a counter. -/
theorem encode_table (key : KeyAt) (c : Counter) :
    evalH H (encode (param T u) key.lay key.treeIx key.leafIx
        (keyMessageH H (param T u) (seed T u) key.lay key.treeIx key.leafIx) c :
        OracleComp SchemeHashSpec (Option Encoding)) =
      if validLo (lab T u (.inl (.enc key c)) .lo) then
        some (digitsOfLo (lab T u (.inl (.enc key c)) .lo)) else none := by
  rw [keyMessageH_table hH]
  exact (reads_encode hH key c).1

/-! ## The payloads of the honest hashes -/

/-- The payload of a chain step. -/
theorem step_payload (index : Index) (lay : Layer) (c : ChainIndex) (step : ChainStep) :
    payOf (Ix.atoms (.inl (.step (keyOn index lay) c step))) (lab T u) =
      bytesLE hashBytes (chainValueH H (param T u) (seed T u) lay (treeIndexAt index lay)
        (leafIndexAt index lay) c step.val) := by
  change payOf [chainAtom (keyOn index lay) c step.val] (lab T u) = _
  rw [payOf_singleton, Atom.eval_of_isValue (isValue_chainAtom _ _ _),
    chainValueH_table hH index lay c (by have := step.isLt; omega)]

/-- The payload of a FORS leaf. -/
theorem fleaf_payload (index : Index) (κ : FTree) (leaf : FLeaf) :
    payOf (Ix.atoms (.inr (.fleaf index κ leaf))) (lab T u) =
      bytesLE hashBytes (forsSecretH H (param T u) (seed T u) index κ leaf) := by
  change payOf [secAtom (.inr (.fsec index κ)) leaf.val] (lab T u) = _
  rw [payOf_singleton, Atom.eval_of_isValue (isValue_secAtom _ _), forsSecretH_table hH]

/-- **An honest hash of the key is the input of a node** that is not an encoding: its payload is
the honest payload and its address aims at the node's first `n` bytes. -/
theorem honest_node {dom : HashDomain} {honest : HashInput}
    (h : HonestInput H (param T u) (seed T u) dom honest) :
    ∃ i : Ix, i.site = .tweak dom ∧ payOf i.atoms (lab T u) = honest ∧ aim dom = some (i, .lo) := by
  cases h with
  | chain index lay c step =>
    exact ⟨.inl (.step (keyOn index lay) c step), rfl, step_payload hH index lay c step,
      aim_of_site rfl rfl fun ⟨L, n, he, _⟩ => by cases he⟩
  | leaf index lay =>
    refine ⟨.inl (.wpk (keyOn index lay)), rfl, ?_,
      aim_of_site rfl rfl fun ⟨L, n, he, _⟩ => by cases he⟩
    change payOf (List.ofFn fun c => chainAtom (keyOn index lay) c (chainLength - 1)) (lab T u) = _
    rw [payOf_ofFn _ (fun c => isValue_chainAtom _ _ _)]
    unfold leafPayload
    exact congrArg (fun f => (List.ofFn f).flatMap (bytesLE hashBytes))
      (funext fun c => (chainValueH_table hH index lay c le_rfl).symm)
  | node index lay level nodeIdx hlevel hnode =>
    have hle := keptHeight_le_layerHeight lay
    have hn : nodeIdx < 2 ^ (layerHeight lay - (level + 1)) :=
      lt_of_lt_of_le hnode (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 2 * nodeIdx + 1 < 2 ^ (layerHeight lay - level) := child_lt (by omega) hn
    refine ⟨.inl (.node lay ⟨(treeIndexAt index lay).val, treeIndexAt_lt index lay⟩
      ⟨level, hlevel⟩ ⟨nodeIdx, hn⟩), rfl, ?_, aim_of_site rfl rfl ?_⟩
    · change payOf [nodeAtom lay (treeIndexAt index lay).val level (2 * nodeIdx),
        nodeAtom lay (treeIndexAt index lay).val level (2 * nodeIdx + 1)] (lab T u) = _
      rw [payOf_pair, Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
        Atom.eval_of_isValue (isValue_nodeAtom _ _ _ _),
        ← nodeH_table hH index lay hlevel.le (by omega), ← nodeH_table hH index lay hlevel.le h2]
      rfl
    · rintro ⟨L, n, he, hoff⟩
      simp only [HashDomain.node.injEq] at he
      obtain ⟨rfl, -, rfl, rfl⟩ := he
      have h0 : keptHeight topLayer - (level + 1) = 0 := by have := hoff.2.1; omega
      rw [h0, pow_zero] at hnode
      exact hoff.2.2.2 (by omega)
  | spine steps hsteps =>
    refine ⟨.inl (.spine ⟨steps, by omega⟩), rfl, ?_,
      aim_of_site rfl rfl fun ⟨L, n, he, hoff⟩ => ?_⟩
    · change payOf [spineAtom steps, secAtom (.inl .sur) steps] (lab T u) = _
      have hsur := surrogateH_table hH (level := keptHeight topLayer + steps) (by omega) hsteps
      rw [Nat.add_sub_cancel_left] at hsur
      rw [payOf_pair, Atom.eval_of_isValue (isValue_spineAtom _),
        Atom.eval_of_isValue (isValue_secAtom _ _), spineH_table hH (by omega), hsur]
      rfl
    · simp only [HashDomain.node.injEq] at he
      exact hoff.2.2.2 he.2.2.2.symm
  | forsLeaf index κ leaf =>
    exact ⟨.inr (.fleaf index κ leaf), rfl, fleaf_payload hH index κ leaf,
      aim_of_site rfl rfl fun ⟨L, n, he, _⟩ => by cases he⟩
  | forsNode index κ level node hnode =>
    have hl := level.isLt
    have h1 : 2 * node.val < 2 ^ (forsHeight - level.val) := by
      rw [show forsHeight - level.val = (forsHeight - (level.val + 1)) + 1 by omega, pow_succ]
      omega
    have h2 : 2 * node.val + 1 < 2 ^ (forsHeight - level.val) := by
      rw [show forsHeight - level.val = (forsHeight - (level.val + 1)) + 1 by omega, pow_succ]
      omega
    refine ⟨.inr (.fnode index κ level ⟨node.val, hnode⟩), rfl, ?_,
      aim_of_site rfl rfl fun ⟨L, n, he, _⟩ => by cases he⟩
    change payOf [fnodeAtom index κ level.val (2 * node.val),
      fnodeAtom index κ level.val (2 * node.val + 1)] (lab T u) = _
    rw [payOf_pair, Atom.eval_of_isValue (isValue_fnodeAtom _ _ _ _),
      Atom.eval_of_isValue (isValue_fnodeAtom _ _ _ _),
      ← forsNodeH_table hH index κ hl.le h1, ← forsNodeH_table hH index κ hl.le h2]
    rfl
  | forsRoots index =>
    refine ⟨.inr (.froots index), rfl, ?_, aim_of_site rfl rfl fun ⟨L, n, he, _⟩ => by cases he⟩
    change payOf (List.ofFn fun κ => fnodeAtom index κ forsHeight 0) (lab T u) = _
    rw [payOf_ofFn _ (fun κ => isValue_fnodeAtom _ _ _ _)]
    unfold rootsPayload
    exact congrArg (fun f => (List.ofFn f).flatMap (bytesLE hashBytes))
      (funext fun κ => (forsNodeH_table hH index κ le_rfl (by simp)).symm)

/-! ## The signatures of the key -/

/-- The counter of a signature of the key at a layer is the one that the search of the key on the
path of the index of its digest finds. -/
theorem sign_table {message : Message} {sig : Signature}
    (h : evalH H (Seeded.sign (tableSecretKey T u) message : OracleComp SchemeHashSpec _) = some sig)
    (lay : Layer) :
    ∃ d, encSearch (lab T u)
      (keyOn (digestIndex (digestOf H (tablePublicKey T u) message sig.randomness)) lay)
      encodingAttemptLimit 0 = some ((sig.layers lay).counter, d) := by
  rw [evalH_sign_tail] at h
  split at h
  · exact absurd h (by simp)
  · rename_i randomness index _
    rw [(reads_signTail hH _ _).1] at h
    unfold tableTail tailOf at h
    rw [Option.map_map] at h
    obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, allSome_eq_some hfound lay⟩

/-! ## Hidden inputs -/

/-- **A step of a chain below what the listed signatures open has a part that is not public**, when
the listed signatures are honest and every opened index is that of the digest of one of them. -/
theorem hiddenChain_not_pub {signed : List (Message × Signature)}
    (hsigned : Signed H (seed T u) signed) {Ou : Index → Sel → Prop}
    (hOu : ∀ index sel, Ou index sel →
      ∃ e ∈ signed, signedDigest H (tablePublicKey T u) e = (index, sel))
    {index : Index} {lay : Layer} {c : ChainIndex} {step : ChainStep}
    (hhidden : ChainHidden H (seed T u) signed index lay c step) :
    ¬ (chainAtom (keyOn index lay) c step.val).Pub (PubIx (lab T u) Ou) := by
  intro hpub
  obtain ⟨d, ⟨index', sel, ho, hk⟩, hd, hle⟩ :=
    (chainAtom_pub_iff (keyOn index lay) c (by have := step.isLt; omega)).mp hpub
  obtain ⟨e, he, hed⟩ := hOu index' sel ho
  have hidx : (signedDigest H (tablePublicKey T u) e).1 = index' := by rw [hed]
  have hkey : keyAt (signedDigest H (publicKeyOf H (seed T u)) e).1 lay = keyAt index lay := by
    rw [publicKeyOf_table hH, hidx]
    exact keyAt_eq_of_keyOn hk
  obtain ⟨word, hword, hlt⟩ := hhidden e he hkey
  rw [publicKeyOf_table hH] at hword
  have hsig := hsigned e he
  rw [secretKeyOf_table hH] at hsig
  obtain ⟨d', hs⟩ := sign_table hH hsig lay
  have hk' : keyOn (digestIndex (digestOf H (tablePublicKey T u) e.1 e.2.randomness)) lay =
      keyOn index lay := by
    have : digestIndex (digestOf H (tablePublicKey T u) e.1 e.2.randomness) = index' := hidx
    rw [this]
    exact hk
  rw [hk'] at hs
  obtain ⟨k, -, -, -, hval, hd', -⟩ := encSearch_spec _ _ _ _ hs
  have hdd : d = d' := by
    unfold digitsOf at hd
    rw [hs] at hd
    exact (Option.some.inj hd).symm
  have hw := hword.symm.trans (encode_table hH (keyOn index lay) (e.2.layers lay).counter)
  rw [ite_eq_left hval] at hw
  have hwd : word = d := by rw [hdd, hd']; exact (Option.some.inj hw)
  rw [hwd] at hlt
  omega

/-- **The secret of a FORS leaf that no listed signature opens is not public**, when every opened
selection is that of the digest of a listed signature at its index. -/
theorem hiddenSecret_not_pub {signed : List (Message × Signature)} {Ou : Index → Sel → Prop}
    (hOu : ∀ index sel, Ou index sel →
      ∃ e ∈ signed, signedDigest H (tablePublicKey T u) e = (index, sel))
    {index : Index} {κ : FTree} {leaf : FLeaf}
    (hunopened : ¬∃ s ∈ openedAt H (publicKeyOf H (seed T u)) signed index, s κ = leaf) :
    ¬ (secAtom (.inr (.fsec index κ)) leaf.val).Pub (PubIx (lab T u) Ou) := by
  intro hpub
  rw [secAtom_eq (leaf_lt_shakeSlots leaf)] at hpub
  obtain ⟨s, hs, hj⟩ := hpub
  obtain ⟨e, he, hed⟩ := hOu index s hs
  refine hunopened ⟨s, ?_, Fin.ext hj⟩
  rw [publicKeyOf_table hH]
  unfold openedAt Cover.openedAt
  refine List.mem_map.mpr ⟨(index, s), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e, he, hed⟩, ?_⟩, rfl⟩
  simp

/-! ## Surrogates -/

omit hH in
/-- **A node at an address off the spine has a part that is never public**: it is a node of the top
tree at the kept height outside the kept subtree, and its left child is outside it too. -/
theorem offSpine_not_pub {lab : Ix → Tag → Digest} {Ou : Index → Sel → Prop} {L n : ℕ}
    (hoff : OffSpine L n) {i : Ix} (hs : i.site = .tweak (.node topLayer rootTree L n)) :
    ∃ atom ∈ i.atoms, ¬ atom.Pub (PubIx lab Ou) := by
  rcases i with (_ | _ | _ | _ | ⟨lay, tree, z, m⟩ | s | _) | (_ | _ | _ | _) <;>
    simp only [Ix.site, Site.tweak.injEq, reduceCtorEq, HashDomain.node.injEq] at hs
  · obtain ⟨rfl, -, hz, hm⟩ := hs
    have hzk := z.isLt
    have hle := keptHeight_le_layerHeight topLayer
    have hmlt := m.isLt
    have hk1 : keptHeight topLayer - z.val = 1 := by have := hoff.2.1; omega
    refine ⟨nodeAtom topLayer tree.val z.val (2 * m.val), by simp [Ix.atoms], fun hpub => ?_⟩
    have hsub : layerHeight topLayer - z.val = (layerHeight topLayer - (z.val + 1)) + 1 := by omega
    have hchild := ((nodeAtom_pub_iff (lab := lab) (Ou := Ou) tree.isLt (by omega)
      (by rw [hsub, pow_succ]; omega)).mp hpub).1
    refine hchild ⟨rfl, ?_⟩
    rw [hk1, pow_one, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hm]
    exact hoff.2.2.2
  · exact absurd hs.2.2.2.symm hoff.2.2.2

/-! ## Signed encodings -/

/-- **The encoding that a listed signature signs at a layer** is the encoding of the key on the path
of the index of its digest under the counter that the search of the key finds. -/
theorem encoding_node {signed : List (Message × Signature)} (hsigned : Signed H (seed T u) signed)
    {e : Message × Signature} (he : e ∈ signed) (lay : Layer) :
    ∃ d, encSearch (lab T u) (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
        encodingAttemptLimit 0 = some ((e.2.layers lay).counter, d) ∧
      keyMessageH H (param T u) (seed T u) lay
          (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
          (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay) ++
          bytesBE 4 (e.2.layers lay).counter =
        payOf (Ix.atoms (.inl (.enc (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
          (e.2.layers lay).counter))) (lab T u) := by
  have hsig := hsigned e he
  rw [secretKeyOf_table hH] at hsig
  obtain ⟨d, hs⟩ := sign_table hH hsig lay
  refine ⟨d, hs, ?_⟩
  have hm := keyMessageH_table hH (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
  change keyMessageH H (param T u) (seed T u) lay
    (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
    (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay) = _ at hm
  change _ = payOf [messageAtom _, .const (bytesBE 4 (e.2.layers lay).counter)] (lab T u)
  rw [payOf_pair, Atom.eval_of_isValue (isValue_messageAtom _), hm]
  rfl

end Labelled

end leanSphincs.MultiUser.Core

end
