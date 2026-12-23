module

public import Proof.MultiUser.Reduction.Public
public import Proof.MultiUser.Simulator.Known

@[expose] public section

/-!
# What the queries to the keys reveal

The programs of `Reduction/Translate.lean` that answer the queries to the keys only reveal values
of the table (`RevealsT`). This file lists the coordinates that each of them reveals (`pkCoords`,
`walkCoords`, `searchCoords`, `layerCoords`, `openingCoords`, `tailCoords`) and shows that these
are public (`PubT`): for the tail of a signature, once its index and selection are among the opened
ones.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

/-! ## Sequences of reveals -/

section Sequence

variable {κ : Type} {R : κ → Type} {ι D' Rng' : Type} [DecidableEq κ] [∀ c, DecidableEq (R c)]
  [∀ c, Fintype (R c)] [DecidableEq D'] [SampleableType Rng'] [∀ c, Inhabited (R c)]
  {G : Graph κ R ι D' Rng'} {T : ∀ c, R c}

omit [Params] in
/-- A program that reveals, then one that reveals. -/
theorem RevealsT.bind' {α β : Type} {X : Prog D' Rng' κ R α} {f : α → Prog D' Rng' κ R β} {a : α}
    {b : β} {cs cs' cs'' : List κ} (hx : RevealsT G T X a cs) (hf : RevealsT G T (f a) b cs')
    (h : cs'' = cs ++ cs') : RevealsT G T (X >>= f) b cs'' :=
  h ▸ hx.bind hf

omit [Params] in
theorem RevealsT.sequenceFin {α : Type} : ∀ (size : ℕ) {f : Fin size → Prog D' Rng' κ R α}
    {v : Fin size → α} {cs : Fin size → List κ}, (∀ i, RevealsT G T (f i) (v i) (cs i)) →
    RevealsT G T (Concrete.sequenceFin f) v (List.ofFn cs).flatten
  | 0, f, v, cs, _ => by
    rw [Concrete.sequenceFin]
    exact (RevealsT.pure Fin.elim0).congr (funext fun i => i.elim0) (by simp)
  | size + 1, f, v, cs, h => by
    rw [Concrete.sequenceFin]
    have hrest := RevealsT.sequenceFin size (f := fun i => f i.succ) fun i => h i.succ
    refine RevealsT.congr (RevealsT.bind' (h 0) (RevealsT.bind' hrest (RevealsT.pure _) rfl) rfl)
      ?_ ?_
    · exact funext fun i => Fin.cases rfl (fun _ => rfl) i
    · rw [List.ofFn_succ, List.flatten_cons, List.append_nil]

omit [Params] in
theorem RevealsT.sequenceDep_some : ∀ {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → Prog D' Rng' κ R (Option (α i))} {v : (i : Fin size) → α i}
    {cs : Fin size → List κ}, (∀ i, RevealsT G T (f i) (some (v i)) (cs i)) →
    RevealsT G T (Concrete.sequenceDep f) (some v) (List.ofFn cs).flatten
  | 0, α, f, v, cs, _ => by
    rw [Concrete.sequenceDep]
    exact (RevealsT.pure _).congr (congrArg some (funext fun i => i.elim0)) (by simp)
  | size + 1, α, f, v, cs, h => by
    rw [Concrete.sequenceDep]
    have hrest := RevealsT.sequenceDep_some (α := fun i => α i.succ) (f := fun i => f i.succ)
      (v := fun i => v i.succ) fun i => h i.succ
    refine RevealsT.congr (RevealsT.bind' (h 0) (RevealsT.bind' hrest (RevealsT.pure _) rfl) rfl)
      ?_ ?_
    · exact congrArg some (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    · rw [List.ofFn_succ, List.flatten_cons, List.append_nil]

end Sequence

/-! ## The first valid counter -/

omit [Params] in
theorem allSome_eq_some {size : ℕ} {α : Fin size → Type} {v : (i : Fin size) → Option (α i)}
    {w : (i : Fin size) → α i} (h : Completeness.allSome v = some w) (i : Fin size) :
    v i = some (w i) := by
  unfold Completeness.allSome at h
  split at h
  · rename_i hall
    obtain rfl := Option.some.inj h
    simp
  · exact absurd h (by simp)

/-- **What the search of a counter returns**: the first counter from `counter` on whose encoding
is valid, with its digits. -/
theorem encSearch_spec (lab : Ix → Tag → Digest) (key : KeyAt) :
    ∀ (attempts counter : ℕ) {c : Counter} {d : Encoding},
      encSearch lab key attempts counter = some (c, d) →
      ∃ k, counter ≤ k ∧ k < counter + attempts ∧ c = BitVec.ofNat counterBits k ∧
        validLo (lab (.inl (.enc key c)) .lo) ∧ d = digitsOfLo (lab (.inl (.enc key c)) .lo) ∧
        ∀ k', counter ≤ k' → k' < k →
          ¬ validLo (lab (.inl (.enc key (BitVec.ofNat counterBits k'))) .lo)
  | 0, _, _, _, h => by simp [encSearch] at h
  | attempts + 1, counter, c, d, h => by
    rw [encSearch] at h
    split at h
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨counter, le_rfl, by omega, rfl, hv, rfl, fun k' h1 h2 => by omega⟩
    · rename_i hv
      obtain ⟨k, hk1, hk2, hc, hval, hd, hbelow⟩ := encSearch_spec lab key attempts (counter + 1) h
      refine ⟨k, by omega, by omega, hc, hval, hd, fun k' h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hv
      · exact hbelow k' hlt h2

/-- The counter that the search of a key finds is below the limit of attempts, as a number. -/
theorem encSearch_toNat {lab : Ix → Tag → Digest} {key : KeyAt} {c : Counter} {d : Encoding}
    (h : encSearch lab key encodingAttemptLimit 0 = some (c, d)) :
    ∃ k, k < encodingAttemptLimit ∧ c = BitVec.ofNat counterBits k ∧ c.toNat = k ∧
      validLo (lab (.inl (.enc key c)) .lo) ∧ d = digitsOfLo (lab (.inl (.enc key c)) .lo) ∧
      ∀ k' < k, ¬ validLo (lab (.inl (.enc key (BitVec.ofNat counterBits k'))) .lo) := by
  obtain ⟨k, -, hk, hc, hval, hd, hbelow⟩ := encSearch_spec lab key _ 0 h
  have hk' : k < 2 ^ counterBits := by
    simpa [encodingAttemptLimit, counterBits] using hk
  refine ⟨k, by omega, hc, ?_, hval, hd, fun k' hk'' => hbelow k' (Nat.zero_le _) hk''⟩
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk']

/-! ## The nodes that `treeNodes` stores -/

/-- The node that `treeNodes` stores at a height and an index is a node under the node it computes. -/
theorem keptAtom_eq (lay : Layer) (tree : ℕ) : ∀ (L n z i : ℕ),
    ∃ z' n', keptAtom lay tree L n z i = nodeAtom lay tree z' n' ∧ z' ≤ L ∧ n' / 2 ^ (L - z') = n
  | 0, n, _, _ => ⟨0, n, rfl, le_rfl, by simp⟩
  | L + 1, n, z, i => by
    simp only [keptAtom]
    split
    · exact ⟨L + 1, n, rfl, le_rfl, by simp⟩
    · have step : ∀ m, m / 2 = n → (∃ z' n', keptAtom lay tree L m z i = nodeAtom lay tree z' n' ∧
          z' ≤ L ∧ n' / 2 ^ (L - z') = m) →
          ∃ z' n', keptAtom lay tree L m z i = nodeAtom lay tree z' n' ∧ z' ≤ L + 1 ∧
            n' / 2 ^ (L + 1 - z') = n := by
        rintro m hm ⟨z', n', h1, h2, h3⟩
        refine ⟨z', n', h1, by omega, ?_⟩
        rw [show L + 1 - z' = (L - z') + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, h3, hm]
      split
      · exact step (2 * n) (by omega) (keptAtom_eq lay tree L (2 * n) z i)
      · exact step (2 * n + 1) (by omega) (keptAtom_eq lay tree L (2 * n + 1) z i)

/-! ## The coordinates -/

/-- The coordinate of an atom of the key of a user (none for a constant). -/
def atomCoords (u : Fin N) : Atom Ix → List (Coord N)
  | .part i t => [partC (ixNode u i) t]
  | .const _ => []

/-- The coordinates of the public key of a user. -/
def pkCoords (u : Fin N) : List (Coord N) :=
  [paramC u] ++ (atomCoords u (spineAtom (layerHeight topLayer - keptHeight topLayer)) ++ [])

/-- The coordinates of the base randomizer of a message. -/
def walkCoords (u : Fin N) (message : Message) : List (Coord N) :=
  [partC (randNode u message) .lo]

/-- The coordinates that the search of a counter reveals: the encodings up to the first valid one. -/
def searchCoords (T : Table N) (u : Fin N) (key : KeyAt) : ℕ → ℕ → List (Coord N)
  | 0, _ => []
  | attempts + 1, counter =>
    [partC (ixNode u (.inl (.enc key (BitVec.ofNat counterBits counter)))) .lo] ++
      if validLo (lab T u (.inl (.enc key (BitVec.ofNat counterBits counter))) .lo) then []
      else searchCoords T u key attempts (counter + 1)

/-- The coordinates of the signature of a layer. -/
def layerCoords (u : Fin N) (index : Index) (lay : Layer) (found : Counter × Encoding) :
    List (Coord N) :=
  (List.ofFn fun i : ChainIndex => atomCoords u (chainAtom (keyOn index lay) i (found.2 i).val)).flatten ++
    ((List.ofFn fun level : Fin (layerHeight lay) =>
      atomCoords u (pathAtom index lay level.val)).flatten ++ [])

/-- The coordinates of the FORS opening of a selection. -/
def openingCoords (u : Fin N) (index : Index) (sel : Sel) : List (Coord N) :=
  (List.ofFn fun κ : FTree => atomCoords u (secAtom (.inr (.fsec index κ)) (sel κ).val) ++
    ((List.ofFn fun level : FLevel =>
      atomCoords u (fnodeAtom index κ level.val (Nat.xor ((sel κ).val / 2 ^ level.val) 1))).flatten ++
      [])).flatten

/-- The coordinates of the tail of a signature: the searches of all layers; the opening and the
layers if every search finds a counter. -/
def tailCoords (T : Table N) (u : Fin N) (index : Index) (sel : Sel) : List (Coord N) :=
  (List.ofFn fun lay : Layer => searchCoords T u (keyOn index lay) encodingAttemptLimit 0).flatten ++
    match Completeness.allSome fun lay : Layer =>
        encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0 with
    | none => []
    | some found => openingCoords u index sel ++
        ((List.ofFn fun lay => layerCoords u index lay (found lay)).flatten ++ [])

/-! ## The programs reveal them -/

variable {T : Table N}

theorem revealsT_revealPart (b : Node N) (t : Tag) :
    RevealsT (builder N).graph T (revealPart b t) (part T b t) [partC b t] :=
  (RevealsT.reveal (G := (builder N).graph) (T := T) (partC b t)).map _

theorem revealsT_revealAtom (u : Fin N) (atom : Atom Ix) :
    RevealsT (builder N).graph T (revealAtom u atom) (atomVal (lab T u) atom) (atomCoords u atom) := by
  cases atom with
  | part i t => exact revealsT_revealPart _ _
  | const value => exact RevealsT.pure _

theorem revealsT_revealPublicKey (u : Fin N) :
    RevealsT (builder N).graph T (revealPublicKey u) (tablePublicKey T u) (pkCoords u) := by
  unfold revealPublicKey pkCoords
  refine RevealsT.bind' (RevealsT.reveal _) ?_ rfl
  refine RevealsT.bind' (revealsT_revealAtom u _) ?_ rfl
  exact RevealsT.pure _

theorem revealsT_revealWalk (u : Fin N) (message : Message) :
    RevealsT (builder N).graph T (revealWalk u message) (tableWalk T u message)
      (walkCoords u message) :=
  (revealsT_revealPart _ _).map _

theorem revealsT_revealSearch (u : Fin N) (key : KeyAt) : ∀ attempts counter : ℕ,
    RevealsT (builder N).graph T (revealSearch u key attempts counter)
      (encSearch (lab T u) key attempts counter) (searchCoords T u key attempts counter)
  | 0, _ => RevealsT.pure _
  | attempts + 1, counter => by
    rw [revealSearch, encSearch, searchCoords]
    refine RevealsT.bind' (revealsT_revealPart _ _) ?_ rfl
    change RevealsT _ _ (if validLo (lab T u _ .lo) then _ else _) _ _
    split
    · exact RevealsT.pure _
    · exact revealsT_revealSearch u key attempts (counter + 1)

theorem revealsT_revealLayer (u : Fin N) (index : Index) (lay : Layer)
    (found : Counter × Encoding) :
    RevealsT (builder N).graph T (revealLayer u index lay found)
      (layerOf (lab T u) index lay found) (layerCoords u index lay found) := by
  unfold revealLayer layerCoords
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun i => revealsT_revealAtom u _) ?_ rfl
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun z => revealsT_revealAtom u _) ?_ rfl
  exact RevealsT.pure _

theorem revealsT_revealOpening (u : Fin N) (index : Index) (sel : Sel) :
    RevealsT (builder N).graph T (revealOpening u index sel) (openingOf (lab T u) index sel)
      (openingCoords u index sel) := by
  unfold revealOpening openingCoords
  refine RevealsT.sequenceFin _ fun κ => ?_
  refine RevealsT.bind' (revealsT_revealAtom u _) ?_ rfl
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun level => revealsT_revealAtom u _) ?_ rfl
  exact RevealsT.pure _

/-- **The tail by reveals reveals the coordinates of the tail.** -/
theorem revealsT_revealTail (u : Fin N) (index : Index) (sel : Sel) :
    RevealsT (builder N).graph T (revealTail u index sel) (tableTail T u index sel)
      (tailCoords T u index sel) := by
  unfold revealTail tailCoords tableTail tailOf
  refine RevealsT.bind' (RevealsT.sequenceFin _ fun lay => revealsT_revealSearch u _ _ _) ?_ rfl
  rcases Completeness.allSome fun lay : Layer =>
      encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0 with _ | found
  · exact RevealsT.pure _
  · refine RevealsT.bind' (revealsT_revealOpening u index sel) ?_ rfl
    refine RevealsT.bind' (RevealsT.sequenceDep_some fun lay =>
      (revealsT_revealLayer u index lay (found lay)).map some) ?_ rfl
    exact RevealsT.pure _

/-! ## The coordinates are public -/

variable {O : List (Fin N × Index × Sel)}

theorem pub_atomCoords {u : Fin N} {atom : Atom Ix} (h : atom.Pub (PubIx (lab T u) (openedOf O u))) :
    ∀ c ∈ atomCoords u atom, PubT T O c := by
  intro c hc
  cases atom with
  | part i t =>
    simp only [atomCoords, List.mem_singleton] at hc
    subst hc
    exact h
  | const value => simp [atomCoords] at hc

/-- A leaf or a node of a tree is public if it is in the kept subtree when in the top layer, and its
tree is on the path of an opened index when below the top layer. -/
theorem nodeAtom_pub_of {lab : Ix → Tag → Digest} {Ou : Index → Sel → Prop} {lay : Layer} {tree : ℕ}
    {height n : ℕ} (hkept : lay = topLayer → n / 2 ^ (keptHeight topLayer - height) = 0)
    (hused : lay ≠ topLayer → ∃ htree : tree < 2 ^ treeBits lay, UsedTree Ou lay ⟨tree, htree⟩) :
    (nodeAtom lay tree height n).Pub (PubIx lab Ou) := by
  have hor : ∀ htree : tree < 2 ^ treeBits lay, lay = topLayer ∨ UsedTree Ou lay ⟨tree, htree⟩ :=
    fun htree => by
      by_cases ht : lay = topLayer
      · exact Or.inl ht
      · obtain ⟨_, hu⟩ := hused ht
        exact Or.inr hu
  cases height with
  | zero =>
    simp only [nodeAtom, leafAtom]
    split
    · rename_i h
      refine ⟨?_, hor h.1⟩
      rintro ⟨hl, hne⟩
      exact hne (by simpa using hkept hl)
    · trivial
  | succ z =>
    simp only [nodeAtom]
    split
    · rename_i h
      exact ⟨fun ⟨hl, hne⟩ => hne (hkept hl), hor h.1⟩
    · trivial

/-- A leaf or a node of a FORS tree is public if a selection is opened at its instance. -/
theorem fnodeAtom_pub_of {lab : Ix → Tag → Digest} {Ou : Index → Sel → Prop} {idx : Index}
    {κ : FTree} {height n : ℕ} (h : ∃ s, Ou idx s) : (fnodeAtom idx κ height n).Pub (PubIx lab Ou) := by
  cases height with
  | zero =>
    simp only [fnodeAtom]
    split
    · exact h
    · trivial
  | succ lv =>
    simp only [fnodeAtom]
    split
    · exact h
    · trivial

/-- The root of a key is public. -/
theorem spineAtom_pub_all {lab : Ix → Tag → Digest} {Ou : Index → Sel → Prop} (s : ℕ) :
    (spineAtom s).Pub (PubIx lab Ou) := by
  cases s with
  | zero =>
    exact nodeAtom_pub_of (fun _ => by simp) (fun h => absurd rfl h)
  | succ s => exact spineAtom_pub (Nat.succ_pos s)

theorem pub_pkCoords (u : Fin N) : ∀ c ∈ pkCoords (N := N) u, PubT T O c := by
  intro c hc
  unfold pkCoords at hc
  rw [List.append_nil, List.mem_append, List.mem_singleton] at hc
  rcases hc with rfl | hc
  · exact (rfl : Tag.param = Tag.param)
  · exact pub_atomCoords (spineAtom_pub_all _) c hc

theorem pub_walkCoords (u : Fin N) (message : Message) :
    ∀ c ∈ walkCoords (N := N) u message, PubT T O c := by
  intro c hc
  simp only [walkCoords, List.mem_singleton] at hc
  subst hc
  trivial

theorem pub_searchCoords (u : Fin N) (key : KeyAt) : ∀ (attempts counter : ℕ),
    ∀ c ∈ searchCoords T u key attempts counter, PubT T O c
  | 0, _, c, hc => by simp [searchCoords] at hc
  | attempts + 1, counter, c, hc => by
    rw [searchCoords, List.mem_append, List.mem_singleton] at hc
    rcases hc with rfl | hc
    · trivial
    · split at hc
      · simp at hc
      · exact pub_searchCoords u key attempts (counter + 1) c hc

/-- The search reveals the encodings up to the first valid one. -/
theorem mem_searchCoords (T : Table N) (u : Fin N) (key : KeyAt) :
    ∀ (attempts counter k : ℕ), counter ≤ k → k < counter + attempts →
      (∀ k', counter ≤ k' → k' < k →
        ¬ validLo (lab T u (.inl (.enc key (BitVec.ofNat counterBits k'))) .lo)) →
      partC (ixNode u (.inl (.enc key (BitVec.ofNat counterBits k)))) .lo ∈
        searchCoords T u key attempts counter
  | 0, counter, k, h1, h2, _ => by omega
  | attempts + 1, counter, k, h1, h2, hbelow => by
    rw [searchCoords, List.mem_append, List.mem_singleton]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [ite_eq_right (hbelow counter le_rfl hlt)]
      exact mem_searchCoords T u key attempts (counter + 1) k hlt (by omega)
        fun k' h1' h2' => hbelow k' (by omega) h2'

/-- The path of the key of a layer on the path of an opened index is public. -/
theorem pathAtom_pub {u : Fin N} {index : Index} {sel : Sel}
    (hO : (u, index, sel) ∈ O) (lay : Layer) (level : Fin (layerHeight lay)) :
    (pathAtom index lay level.val).Pub (PubIx (lab T u) (openedOf O u)) := by
  unfold pathAtom
  split
  · rename_i hlay
    split
    · obtain ⟨z', n', heq, hz', hn'⟩ := keptAtom_eq topLayer 0 (keptHeight topLayer) 0 level.val
        (Nat.xor ((leafIndexAt index lay).val / 2 ^ level.val) 1)
      rw [heq]
      exact nodeAtom_pub_of (fun _ => hn') (fun h => absurd rfl h)
    · unfold secAtom
      split <;> trivial
  · rename_i hlay
    have hne : lay ≠ topLayer := fun h => hlay (by rw [h]; rfl)
    exact nodeAtom_pub_of (fun h => absurd h hne) fun _ =>
      ⟨treeIndexAt_lt index lay, index, sel, hO, rfl⟩

/-- The signature of a layer on the path of an opened index is public. -/
theorem pub_layerCoords {u : Fin N} {index : Index} {sel : Sel}
    (hO : (u, index, sel) ∈ O) (lay : Layer) {found : Counter × Encoding}
    (hfound : encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0 = some found) :
    ∀ c ∈ layerCoords u index lay found, PubT T O c := by
  intro c hc
  unfold layerCoords at hc
  rw [List.append_nil, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    have hlt := (found.2 i).isLt
    refine pub_atomCoords ((chainAtom_pub_iff _ i (by omega)).mpr
      ⟨found.2, ⟨index, sel, hO, rfl⟩, ?_, le_rfl⟩) c hcl
    unfold digitsOf
    rw [hfound]
    rfl
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hl
    exact pub_atomCoords (pathAtom_pub hO lay z) c hcl

/-- The FORS opening of an opened selection is public. -/
theorem pub_openingCoords {u : Fin N} {index : Index} {sel : Sel} (hO : (u, index, sel) ∈ O) :
    ∀ c ∈ openingCoords u index sel, PubT T O c := by
  intro c hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
  obtain ⟨κ, rfl⟩ := List.mem_ofFn.mp hl
  rw [List.append_nil, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · refine pub_atomCoords ?_ c hcl
    rw [secAtom_eq (leaf_lt_shakeSlots (sel κ))]
    exact ⟨sel, hO, rfl⟩
  · obtain ⟨l', hl', hcl'⟩ := List.mem_flatten.mp hcl
    obtain ⟨level, rfl⟩ := List.mem_ofFn.mp hl'
    exact pub_atomCoords (fnodeAtom_pub_of ⟨sel, hO⟩) c hcl'

/-- **The tail of a signature reveals public values only**, once its index and selection are among
the opened ones if the table has the tail. -/
theorem pub_tailCoords {u : Fin N} {index : Index} {sel : Sel}
    (h : (tableTail T u index sel).isSome = true → (u, index, sel) ∈ O) :
    ∀ c ∈ tailCoords T u index sel, PubT T O c := by
  intro c hc
  unfold tailCoords at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
    obtain ⟨lay, rfl⟩ := List.mem_ofFn.mp hl
    exact pub_searchCoords u _ _ _ c hcl
  · unfold tableTail tailOf at h
    rcases hall : Completeness.allSome (fun lay : Layer =>
        encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0) with _ | found
    · rw [hall] at hc
      simp at hc
    · rw [hall] at hc h
      have hO := h rfl
      simp only [List.append_nil, List.mem_append] at hc
      rcases hc with hc | hc
      · exact pub_openingCoords hO c hc
      · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
        obtain ⟨lay, rfl⟩ := List.mem_ofFn.mp hl
        exact pub_layerCoords hO lay (allSome_eq_some hall lay) c hcl

/-- A tail that the table has reveals, for every layer, the encodings up to the counter that the
search finds. -/
theorem mem_tailCoords_enc (T : Table N) (u : Fin N) (index : Index) (sel : Sel)
    {found : Layer → Counter × Encoding}
    (hall : (Completeness.allSome fun lay : Layer =>
      encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0) = some found)
    (lay : Layer) {k : ℕ} (hk : k ≤ (found lay).1.toNat) :
    partC (ixNode u (.inl (.enc (keyOn index lay) (BitVec.ofNat counterBits k)))) .lo ∈
      tailCoords T u index sel := by
  obtain ⟨k0, hk0, -, htoNat, -, -, hbelow⟩ := encSearch_toNat (allSome_eq_some hall lay)
  unfold tailCoords
  refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨lay, rfl⟩, ?_⟩)
  exact mem_searchCoords T u _ _ 0 k (Nat.zero_le _) (by omega)
    fun k' _ hk' => hbelow k' (by omega)

end leanSphincs.MultiUser.Core

end
