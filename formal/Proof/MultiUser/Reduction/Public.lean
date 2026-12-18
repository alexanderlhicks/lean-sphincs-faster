module

public import Proof.MultiUser.Reduction.Translate
public import Proof.MultiUser.Simulator.Invariant
public import Proof.MultiUser.Simulator.Build

@[expose] public section

/-!
# What the signatures of a table make public

The game with the keys of a table reveals parts of answers: the public keys, the base randomizers
and the tails of the signatures at the indices and selections that it opened (`O`). `PubT T O` is
the set of the coordinates that these make public, with everything that is hashed from them:

* the parameters, the randomizer nodes of all messages, the encodings of all keys, the spine and
  the surrogates;
* the leaves and nodes of the trees, except in the top layer outside the kept subtree (node `0` at
  the kept height): there the key is described as if nothing were pruned, but nothing is revealed;
  below the top layer only in the trees on the path of an opened index;
* the values of the chains of a key on the path of an opened index, from the digit of its first
  valid encoding on (the secrets of the chain starts only for the digits `0`);
* in the FORS instance of an opened index, the secrets that an opened selection selects, and every
  leaf and node of the instance.

A Keccak-256 node is public as a whole (all its parts) or not at all. The seeds, the keys of the
randomizers and the parts of the derivations that the signatures do not read are never public.

The set is closed (`closed_pubT`): a node whose input is made of public values has a public label,
once every opened index lands in the kept subtree. So the simulator keeps its invariant when the
game reveals public values only.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden

variable [Params]

/-! ## Public atoms -/

/-- An atom of a payload is public: a public part, or bytes that do not depend on the key. -/
def Atom.Pub (Q : Ix → Tag → Prop) : Atom Ix → Prop
  | .part i t => Q i t
  | .const _ => True

/-! ## The public parts of a key -/

section Key

/-- The key is on the path of an opened index (`Ou index sel`). -/
def UsedKey (Ou : Index → Sel → Prop) (key : KeyAt) : Prop :=
  ∃ index sel, Ou index sel ∧ keyOn index key.lay = key

/-- The tree of a layer is on the path of an opened index. -/
def UsedTree (Ou : Index → Sel → Prop) (lay : Layer) (tree : Fin (2 ^ treeBits lay)) : Prop :=
  ∃ index sel, Ou index sel ∧ (keyOn index lay).tree = tree

/-- The digits that a key signs: those of its first valid encoding. -/
def digitsOf (lab : Ix → Tag → Digest) (key : KeyAt) : Option Encoding :=
  (encSearch lab key encodingAttemptLimit 0).map Prod.snd

/-- A leaf or a node of the top layer outside the kept subtree (node `0` at the kept height). -/
def HNode.OffKept : HNode → Prop
  | .wpk key => key.lay = topLayer ∧ key.leaf.val / 2 ^ keptHeight topLayer ≠ 0
  | .node lay _ z i => lay = topLayer ∧ i.val / 2 ^ (keptHeight topLayer - (z.val + 1)) ≠ 0
  | _ => False

/-- The parts of the answers of the nodes of a key that are public when the indices and selections
`Ou` are opened (see the module docstring). -/
def PubIx (lab : Ix → Tag → Digest) (Ou : Index → Sel → Prop) : Ix → Tag → Prop
  | .inl (.wsec key), .sec j => ∃ d, UsedKey Ou key ∧ digitsOf lab key = some d ∧
      ∃ i : ChainIndex, i.val = j.val ∧ (d i).val = 0
  | .inl (.wsec _), _ => False
  | .inl (.step key i pos), _ => ∃ d, UsedKey Ou key ∧ digitsOf lab key = some d ∧
      (d i).val ≤ pos.val + 1
  | .inl (.wpk key), _ => ¬ (HNode.wpk key).OffKept ∧
      (key.lay = topLayer ∨ UsedTree Ou key.lay key.tree)
  | .inl (.enc _ _), _ => True
  | .inl (.node lay tree z i), _ => ¬ (HNode.node lay tree z i).OffKept ∧
      (lay = topLayer ∨ UsedTree Ou lay tree)
  | .inl (.spine _), _ => True
  | .inl .sur, _ => True
  | .inr (.fsec idx κ), .sec j => ∃ s, Ou idx s ∧ (s κ).val = j.val
  | .inr (.fsec _ _), _ => False
  | .inr (.fleaf idx _ _), _ => ∃ s, Ou idx s
  | .inr (.fnode idx _ _ _), _ => ∃ s, Ou idx s
  | .inr (.froots idx), _ => ∃ s, Ou idx s

variable {lab : Ix → Tag → Digest} {Ou Ou' : Index → Sel → Prop}

theorem UsedKey.mono {key : KeyAt} (h : UsedKey Ou key) (hO : ∀ index sel, Ou index sel → Ou' index sel) :
    UsedKey Ou' key := by
  obtain ⟨index, sel, ho, hk⟩ := h
  exact ⟨index, sel, hO _ _ ho, hk⟩

theorem UsedTree.mono {lay : Layer} {tree : Fin (2 ^ treeBits lay)} (h : UsedTree Ou lay tree)
    (hO : ∀ index sel, Ou index sel → Ou' index sel) : UsedTree Ou' lay tree := by
  obtain ⟨index, sel, ho, hk⟩ := h
  exact ⟨index, sel, hO _ _ ho, hk⟩

/-- The tree of a key on the path of an opened index is on that path. -/
theorem UsedKey.usedTree {key : KeyAt} (h : UsedKey Ou key) : UsedTree Ou key.lay key.tree := by
  obtain ⟨index, sel, ho, hk⟩ := h
  exact ⟨index, sel, ho, Fin.ext (congrArg (fun k : KeyAt => k.tree.val) hk)⟩

theorem PubIx.mono {i : Ix} {t : Tag} (hpub : PubIx lab Ou i t)
    (hO : ∀ index sel, Ou index sel → Ou' index sel) : PubIx lab Ou' i t := by
  rcases i with (key | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (⟨idx, κ⟩ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx)
  · cases t with
    | sec j =>
      obtain ⟨d, hu, hd, hz⟩ := hpub
      exact ⟨d, hu.mono hO, hd, hz⟩
    | _ => exact hpub
  · obtain ⟨d, hu, hd, hz⟩ := hpub
    exact ⟨d, hu.mono hO, hd, hz⟩
  · exact ⟨hpub.1, hpub.2.imp id fun h => h.mono hO⟩
  · trivial
  · exact ⟨hpub.1, hpub.2.imp id fun h => h.mono hO⟩
  · trivial
  · trivial
  · cases t with
    | sec j =>
      obtain ⟨s, hs, hj⟩ := hpub
      exact ⟨s, hO _ _ hs, hj⟩
    | _ => exact hpub
  · obtain ⟨s, hs⟩ := hpub
    exact ⟨s, hO _ _ hs⟩
  · obtain ⟨s, hs⟩ := hpub
    exact ⟨s, hO _ _ hs⟩
  · obtain ⟨s, hs⟩ := hpub
    exact ⟨s, hO _ _ hs⟩

theorem Atom.Pub.mono {Q Q' : Ix → Tag → Prop} {atom : Atom Ix} (h : atom.Pub Q)
    (hQ : ∀ i t, Q i t → Q' i t) : atom.Pub Q' := by
  cases atom with
  | part i t => exact hQ i t h
  | const _ => trivial

/-! ### Atoms -/

/-- The value of a chain of a key at a position is public exactly if the key is on the path of an
opened index and the position is not below its digit. -/
theorem chainAtom_pub_iff (key : KeyAt) (ci : ChainIndex) {pos : ℕ} (hpos : pos ≤ chainLength - 1) :
    (chainAtom key ci pos).Pub (PubIx lab Ou) ↔
      ∃ d, UsedKey Ou key ∧ digitsOf lab key = some d ∧ (d ci).val ≤ pos := by
  cases pos with
  | zero =>
    simp only [chainAtom, secAtom_eq (chain_lt_shakeSlots ci), Atom.Pub, PubIx]
    constructor
    · rintro ⟨d, hu, hd, i, hi, hz⟩
      obtain rfl : i = ci := Fin.ext hi
      exact ⟨d, hu, hd, by omega⟩
    · rintro ⟨d, hu, hd, hz⟩
      exact ⟨d, hu, hd, ci, rfl, by omega⟩
  | succ p =>
    have hlt : p < chainLength - 1 := by omega
    simp only [chainAtom, dite_eq_left hlt, loAtom, Atom.Pub, PubIx]

/-- A leaf or a node of a tree is public exactly if it is not in the top layer outside the kept
subtree, and below the top layer its tree is on the path of an opened index. -/
theorem nodeAtom_pub_iff {lay : Layer} {tree : ℕ} (htree : tree < 2 ^ treeBits lay) {height n : ℕ}
    (hheight : height ≤ keptHeight lay) (hn : n < 2 ^ (layerHeight lay - height)) :
    (nodeAtom lay tree height n).Pub (PubIx lab Ou) ↔
      ¬ (lay = topLayer ∧ n / 2 ^ (keptHeight topLayer - height) ≠ 0) ∧
        (lay = topLayer ∨ UsedTree Ou lay ⟨tree, htree⟩) := by
  cases height with
  | zero =>
    have h : tree < 2 ^ treeBits lay ∧ n < 2 ^ layerHeight lay := ⟨htree, by simpa using hn⟩
    simp only [nodeAtom, leafAtom, dite_eq_left h, loAtom, Atom.Pub, PubIx, HNode.OffKept,
      Nat.sub_zero]
  | succ z =>
    have h : tree < 2 ^ treeBits lay ∧ z < keptHeight lay ∧
        n < 2 ^ (layerHeight lay - (z + 1)) := ⟨htree, by omega, hn⟩
    simp only [nodeAtom, dite_eq_left h, loAtom, Atom.Pub, PubIx, HNode.OffKept]

/-- A leaf or a node of a FORS tree is public exactly if a selection is opened at its instance. -/
theorem fnodeAtom_pub_iff (idx : Index) (κ : FTree) {height n : ℕ} (hheight : height ≤ forsHeight)
    (hn : n < 2 ^ (forsHeight - height)) :
    (fnodeAtom idx κ height n).Pub (PubIx lab Ou) ↔ ∃ s, Ou idx s := by
  cases height with
  | zero =>
    have h : n < 2 ^ forsHeight := by simpa using hn
    simp only [fnodeAtom, dite_eq_left h, loAtom, Atom.Pub, PubIx]
  | succ lv =>
    have h : lv < forsHeight ∧ n < 2 ^ (forsHeight - (lv + 1)) := ⟨by omega, hn⟩
    simp only [fnodeAtom, dite_eq_left h, loAtom, Atom.Pub, PubIx]

/-- The spine above the kept subtree is public. -/
theorem spineAtom_pub {s : ℕ} (hs : 0 < s) : (spineAtom s).Pub (PubIx lab Ou) := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [spineAtom]
  split <;> trivial

/-- The leaf of the top layer on the path of a landed index is in the kept subtree. -/
theorem keyOn_top_leaf {index : Index} (hland : Landed index) :
    (keyOn index topLayer).leaf.val / 2 ^ keptHeight topLayer = 0 :=
  Completeness.kept_leafIndexAt index hland topLayer

/-- A key on the path of an opened index that lands is not outside the kept subtree. -/
theorem not_offKept_of_used (hland : ∀ index sel, Ou index sel → Landed index) {key : KeyAt}
    (hused : UsedKey Ou key) : ¬ (HNode.wpk key).OffKept := by
  obtain ⟨index, sel, ho, hk⟩ := hused
  rintro ⟨htop, hne⟩
  have hkey : key = keyOn index topLayer := by rw [← hk, htop]
  subst hkey
  exact hne (keyOn_top_leaf (hland index sel ho))

/-- A node of a tree whose left child is public is public. -/
theorem node_pub_of_child {lay : Layer} {tree : Fin (2 ^ treeBits lay)} {z : Fin (keptHeight lay)}
    {n : Fin (2 ^ (layerHeight lay - (z.val + 1)))}
    (h : (nodeAtom lay tree.val z.val (2 * n.val)).Pub (PubIx lab Ou)) (t : Tag) :
    PubIx lab Ou (.inl (.node lay tree z n)) t := by
  have hz := z.isLt
  have hle := keptHeight_le_layerHeight lay
  have hn := n.isLt
  have hsub : layerHeight lay - z.val = (layerHeight lay - (z.val + 1)) + 1 := by omega
  have hchild := (nodeAtom_pub_iff tree.isLt (by omega) (by rw [hsub, pow_succ]; omega)).mp h
  refine ⟨?_, hchild.2⟩
  rintro ⟨rfl, hne⟩
  refine hchild.1 ⟨rfl, ?_⟩
  have hsub' : keptHeight topLayer - z.val = (keptHeight topLayer - (z.val + 1)) + 1 := by omega
  rw [hsub', pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  exact hne

/-! ### Closed -/

/-- **A node hashed at an address whose payload is made of public parts has a public answer**, when
every opened index lands in the kept subtree. -/
theorem pubIx_closed (hland : ∀ index sel, Ou index sel → Landed index) {i : Ix} {dom : HashDomain}
    (hsite : i.site = .tweak dom) (hatoms : ∀ atom ∈ i.atoms, atom.Pub (PubIx lab Ou)) (t : Tag) :
    PubIx lab Ou i t := by
  have hv : 0 < numChains := by have := numChains_eq; omega
  have hw := chainLength_ge
  rcases i with (key | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (⟨idx, κ⟩ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx) <;>
    simp only [Ix.site, reduceCtorEq] at hsite
  · obtain ⟨d, hu, hd, hle⟩ := (chainAtom_pub_iff (pos := pos.val) key ci (by have := pos.isLt; omega)).mp
      (hatoms _ (by simp [Ix.atoms]))
    exact ⟨d, hu, hd, by omega⟩
  · have hmem := hatoms (chainAtom key ⟨0, hv⟩ (chainLength - 1)) (by
      simp only [Ix.atoms]
      exact List.mem_ofFn.mpr ⟨⟨0, hv⟩, rfl⟩)
    obtain ⟨d, hu, -, -⟩ := (chainAtom_pub_iff key _ le_rfl).mp hmem
    exact ⟨not_offKept_of_used hland hu, Or.inr hu.usedTree⟩
  · trivial
  · exact node_pub_of_child (hatoms _ (by simp [Ix.atoms])) t
  · trivial
  · have hmem := hatoms (secAtom (.inr (.fsec idx κ)) l.val) (by simp [Ix.atoms])
    rw [secAtom_eq (leaf_lt_shakeSlots l)] at hmem
    obtain ⟨s, hs, -⟩ := hmem
    exact ⟨s, hs⟩
  · have hmem := hatoms (fnodeAtom idx κ lv.val (2 * l.val)) (by simp [Ix.atoms])
    have hl := l.isLt
    have hlv := lv.isLt
    have hsub : forsHeight - lv.val = (forsHeight - (lv.val + 1)) + 1 := by omega
    exact (fnodeAtom_pub_iff idx κ (by omega) (by rw [hsub, pow_succ]; omega)).mp hmem
  · have hk := Params.forsTrees_pos
    have hmem := hatoms (fnodeAtom idx ⟨0, hk⟩ forsHeight 0) (by
      simp only [Ix.atoms]
      exact List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩)
    exact (fnodeAtom_pub_iff idx _ le_rfl (by simp)).mp hmem

end Key

/-! ## The public coordinates of a table -/

section Table

variable {N : ℕ}

/-- The indices and selections that the game opened for a user. -/
def openedOf (O : List (Fin N × Index × Sel)) (u : Fin N) : Index → Sel → Prop :=
  fun index sel => (u, index, sel) ∈ O

/-- **The public coordinates of a table** when the game opened the indices and selections `O`: no
seed, the parameters, the public parts of the keys, and the randomizer nodes. -/
def PubT (T : Table N) (O : List (Fin N × Index × Sel)) : Coord N → Prop
  | .inl _ => False
  | .inr ((_, .inl _), t) => t = .param
  | .inr ((u, .inr (.inl i)), t) => PubIx (lab T u) (openedOf O u) i t
  | .inr ((_, .inr (.inr _)), _) => True

variable {T : Table N} {O : List (Fin N × Index × Sel)}

theorem PubT.mono {O' : List (Fin N × Index × Sel)} (hO : ∀ e ∈ O, e ∈ O') (c : Coord N)
    (h : PubT T O c) : PubT T O' c := by
  rcases c with u | ⟨⟨u, (d | i | m)⟩, t⟩
  · exact h
  · exact h
  · exact PubIx.mono h fun index sel ho => hO _ ho
  · trivial

/-- A part that the payload of a node of a user reads is a coordinate of its input. -/
theorem mem_insOf_of_part {u : Fin N} {i j : Ix} {t : Tag} {dom : HashDomain}
    (hsite : i.site = .tweak dom) (hmem : Atom.part j t ∈ i.atoms) :
    partC (ixNode u j) t ∈ insOf (ixNode u i) := by
  rw [insOf_tweak u hsite]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(j, t), mem_atomReads.mpr hmem, rfl⟩)

/-- If the coordinates of the input of a node of a user are public, so are the atoms of its
payload. -/
theorem atoms_pub_of_ins {u : Fin N} {i : Ix} {dom : HashDomain} (hsite : i.site = .tweak dom)
    (hins : ∀ c ∈ insOf (ixNode u i), PubT T O c) :
    ∀ atom ∈ i.atoms, atom.Pub (PubIx (lab T u) (openedOf O u)) := by
  intro atom hatom
  cases atom with
  | part j t => exact hins _ (mem_insOf_of_part hsite hatom)
  | const _ => trivial

/-- **The public coordinates are closed** when every opened index lands in the kept subtree. -/
theorem closed_pubT (hland : ∀ e ∈ O, Landed e.2.1) :
    Closed (builder N).graph (PubT T O) := by
  refine Builder.closed_graph _ fun T' b hins c hc => ?_
  change ∀ c ∈ insOf b, PubT T O c at hins
  change c ∈ Tag.all.map (partC b) at hc
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨u, (d | i | m)⟩ := b
  · exact absurd (hins (seedC u) (by simp [insOf])) id
  · rcases hsite : i.site with ⟨read, dom⟩ | dom
    · exact absurd (hins (seedC u) (by rw [insOf_derive u hsite]; simp)) id
    · exact pubIx_closed (fun index sel ho => hland _ ho) hsite (atoms_pub_of_ins hsite hins) t
  · trivial

/-- With a sound simulator, unless a guess at a hidden value was right: a node of a user whose
payload has a part that is not public was not answered. -/
theorem hit_of_logged {s : State D Rng} {hs : HState (Coord N) (Val (N := N)) D Rng}
    (hsound : Sound (builder N).graph T (PubT T O) s hs) {u : Fin N} {i : Ix} {y : Rng}
    (hlog : s.log (build T (ixNode u i)) = some y) {atom : Atom Ix} (hatom : atom ∈ i.atoms)
    (hno : ¬ atom.Pub (PubIx (lab T u) (openedOf O u))) : hs.hit = true := by
  rcases Builder.public_of_sound (builder N) hsound (b := ixNode u i) hlog with hhit | hpub
  · exact hhit
  · rcases hsite : i.site with ⟨read, dom⟩ | dom
    · exfalso
      rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
        simp_all [Ix.site, Ix.atoms]
    · exact absurd (atoms_pub_of_ins hsite hpub atom hatom) hno

end Table

end leanSphincs.MultiUser.Core

end
