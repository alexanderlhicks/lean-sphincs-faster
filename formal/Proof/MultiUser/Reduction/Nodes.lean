module

public import Proof.MultiUser.Reduction.Atoms
public import Proof.MultiUser.Reduction.Formats

@[expose] public section

/-!
# The nodes of the hidden table

The hash inputs of one key, as nodes (`Ix`): for every WOTS+C key of the hypertree (`KeyAt`) its
chain starts (one SHAKE256 derivation), its chain steps, its public key and its encodings, one per
counter; the nodes of every tree up to the kept height (`keptHeight`: the whole tree below the top
layer, the kept subtree in the top layer), the spine above the kept subtree of the top layer, and the
surrogates of the top layer (one SHAKE256 derivation); for every FORS instance and tree its secrets
(one SHAKE256 derivation), its leaves and nodes, and the instance's `T_k`.

The top layer is described as if nothing were pruned up to the kept height: every tree position up
to that height of the top layer is a node, though the key hashes only those of the kept subtree
(node `0` at the kept height and the nodes under it). Every FORS instance and every tree of the lower
layers is a node, though the key hashes only those under the kept instances.

`N` users have the nodes `Node N`: per user the key derivation, the nodes of the key, and the
randomizer of every message. The hidden table (`Table N`) holds a seed per user and every part
(`Tag`) of the answer of every node.
-/

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security.SeedModel

variable [Params]

/-- The bits of the number of a tree of a layer: `h - (heightBelow lay + layerHeight lay)`, `0` at
the top. -/
def treeBits (lay : Layer) : ℕ := totalHeight - (heightBelow lay + layerHeight lay)

/-- A WOTS+C key: leaf `leaf` of tree `tree` of layer `lay` (layer `0` is the top one). -/
structure KeyAt where
  lay : Layer
  tree : Fin (2 ^ treeBits lay)
  leaf : Fin (2 ^ layerHeight lay)
deriving DecidableEq, Fintype

/-- The nodes of the hypertree of one key. -/
inductive HNode where
  /-- The SHAKE256 derivation of the chain starts of a key (`KeygenDomain.ots`, read to `n v`
  bytes). -/
  | wsec (key : KeyAt)
  /-- The chain step that leaves position `pos` of chain `i` of a key (`HashDomain.chain`). -/
  | step (key : KeyAt) (i : ChainIndex) (pos : ChainStep)
  /-- The hash of the chain ends of a key, its leaf (`HashDomain.leaf`). -/
  | wpk (key : KeyAt)
  /-- The encoding of the message of a key under a counter (`HashDomain.encoding`). -/
  | enc (key : KeyAt) (c : Counter)
  /-- Node `i` at level `z + 1` of tree `tree` of layer `lay` (`HashDomain.node lay tree (z + 1) i`),
  for levels up to the kept height of the layer. -/
  | node (lay : Layer) (tree : Fin (2 ^ treeBits lay)) (z : Fin (keptHeight lay))
      (i : Fin (2 ^ (layerHeight lay - (z.val + 1))))
  /-- Node `0` at level `keptHeight topLayer + s + 1` of the top tree: the spine above the kept
  subtree. -/
  | spine (s : Fin (layerHeight topLayer - keptHeight topLayer))
  /-- The SHAKE256 derivation of the surrogates of the top layer (`KeygenDomain.surrogates`). -/
  | sur
deriving DecidableEq, Fintype

/-- The nodes of the FORS instances of one key. -/
inductive FNode where
  /-- The SHAKE256 derivation of the secrets of tree `κ` of instance `idx` (`KeygenDomain.fors`). -/
  | fsec (idx : Index) (κ : FTree)
  /-- Leaf `j` of tree `κ` of instance `idx` (`HashDomain.forsLeaf`). -/
  | fleaf (idx : Index) (κ : FTree) (j : FLeaf)
  /-- Node `j` at height `lv + 1` of tree `κ` of instance `idx` (`HashDomain.forsNode`). -/
  | fnode (idx : Index) (κ : FTree) (lv : FLevel) (j : Fin (2 ^ (forsHeight - (lv.val + 1))))
  /-- `T_k` of instance `idx` (`HashDomain.forsRoots`). -/
  | froots (idx : Index)
deriving DecidableEq, Fintype

/-- The nodes of one key. -/
abbrev Ix := HNode ⊕ FNode

/-- The kind of a node of a key: the three SHAKE256 derivations are `secrets`, the others
`keccak`. -/
def Ix.kind : Ix → Kind
  | .inl (.wsec _) => .secrets
  | .inl .sur => .secrets
  | .inr (.fsec _ _) => .secrets
  | _ => .keccak

/-- The nodes of `N` users: per user, the key derivation (`.inl ()`), the nodes of the key, and the
randomizer of every message. -/
abbrev Node (N : ℕ) := Fin N × (Unit ⊕ Ix ⊕ Message)

/-- The kind of a node: the key derivation is `keys`, a randomizer is `keccak`. -/
def Node.kind {N : ℕ} : Node N → Kind
  | (_, .inl _) => .keys
  | (_, .inr (.inl i)) => i.kind
  | (_, .inr (.inr _)) => .keccak

/-- The width in bits of a part of the answer of a node. -/
def width {N : ℕ} (b : Node N) (t : Tag) : ℕ := kindWidth b.kind t

/-- The coordinates of the table: the seed of a user, and a part of the answer of a node. -/
abbrev Coord (N : ℕ) := Fin N ⊕ (Node N × Tag)

instance {N : ℕ} : DecidableEq (Node N) := @instDecidableEqProd _ _ _ (@instDecidableEqSum _ _ _ _)

instance {N : ℕ} : DecidableEq (Coord N) :=
  @instDecidableEqSum _ _ _ (@instDecidableEqProd _ _ _ _)

instance {N : ℕ} : Fintype (Node N) := instFintypeProd _ _

instance {N : ℕ} : Fintype (Coord N) := instFintypeSum _ _

/-- The values of the table: a seed, or a part of the answer of a node. -/
abbrev Val {N : ℕ} : Coord N → Type :=
  fun c => Sum.elim (fun _ => MasterSeed) (fun bt : Node N × Tag => BitVec (width bt.1 bt.2)) c

instance {N : ℕ} (c : Coord N) : DecidableEq (Val c) := by
  cases c <;> exact inferInstanceAs (DecidableEq (BitVec _))

instance {N : ℕ} (c : Coord N) : Fintype (Val c) := by
  cases c <;> exact inferInstanceAs (Fintype (BitVec _))

instance {N : ℕ} (c : Coord N) : Inhabited (Val c) := by
  cases c <;> exact inferInstanceAs (Inhabited (BitVec _))

instance {N : ℕ} (c : Coord N) : Nonempty (Val c) := ⟨default⟩

instance {N : ℕ} (c : Coord N) : SampleableType (Val c) := by
  cases c <;> exact inferInstanceAs (SampleableType (BitVec _))

/-- The hidden table of `N` users. -/
abbrev Table (N : ℕ) := ∀ c : Coord N, Val c

noncomputable instance {N : ℕ} : Fintype (Table N) := Pi.instFintype

/-! ## Trees and leaves as indices -/

theorem treeBits_le (lay : Layer) : treeBits lay ≤ totalHeight := Nat.sub_le _ _

/-- A tree of a layer as a tree index. -/
def treeIx (lay : Layer) (tree : Fin (2 ^ treeBits lay)) : TreeIndex :=
  ⟨tree.val, tree.isLt.trans_le (Nat.pow_le_pow_right (by decide) (treeBits_le lay))⟩

/-- A leaf of a layer as a leaf index. -/
def leafIx (lay : Layer) (leaf : Fin (2 ^ layerHeight lay)) : LeafIndex :=
  ⟨leaf.val, leaf.isLt.trans_le (Nat.pow_le_pow_right (by decide) (layerHeight_le lay))⟩

/-- The tree of a WOTS+C key as a tree index. -/
def KeyAt.treeIx (key : KeyAt) : TreeIndex := Core.treeIx key.lay key.tree

/-- The leaf of a WOTS+C key as a leaf index. -/
def KeyAt.leafIx (key : KeyAt) : LeafIndex := Core.leafIx key.lay key.leaf

theorem KeyAt.eq_of_val {a b : KeyAt} (hlay : a.lay = b.lay) (htree : a.tree.val = b.tree.val)
    (hleaf : a.leaf.val = b.leaf.val) : a = b := by
  obtain ⟨la, ta, fa⟩ := a
  obtain ⟨lb, tb, fb⟩ := b
  obtain rfl : la = lb := hlay
  obtain rfl : ta = tb := Fin.ext htree
  obtain rfl : fa = fb := Fin.ext hleaf
  rfl

theorem KeyAt.eq_of_ix {a b : KeyAt} (hlay : a.lay = b.lay) (htree : a.treeIx = b.treeIx)
    (hleaf : a.leafIx = b.leafIx) : a = b :=
  KeyAt.eq_of_val hlay (congrArg Fin.val htree) (congrArg Fin.val hleaf)

theorem HNode.node_eq_of_val {la lb : Layer} {ta : Fin (2 ^ treeBits la)} {tb : Fin (2 ^ treeBits lb)}
    {za : Fin (keptHeight la)} {zb : Fin (keptHeight lb)}
    {ia : Fin (2 ^ (layerHeight la - (za.val + 1)))} {ib : Fin (2 ^ (layerHeight lb - (zb.val + 1)))}
    (hlay : la = lb) (htree : ta.val = tb.val) (hz : za.val = zb.val) (hi : ia.val = ib.val) :
    HNode.node la ta za ia = HNode.node lb tb zb ib := by
  subst hlay
  obtain rfl : ta = tb := Fin.ext htree
  obtain rfl : za = zb := Fin.ext hz
  obtain rfl : ia = ib := Fin.ext hi
  rfl

theorem FNode.fnode_eq_of_val {idx idx' : Index} {κ κ' : FTree} {la lb : FLevel}
    {ja : Fin (2 ^ (forsHeight - (la.val + 1)))} {jb : Fin (2 ^ (forsHeight - (lb.val + 1)))}
    (hidx : idx = idx') (hκ : κ = κ') (hl : la = lb) (hj : ja.val = jb.val) :
    FNode.fnode idx κ la ja = FNode.fnode idx' κ' lb jb := by
  subst hidx hκ hl
  obtain rfl : ja = jb := Fin.ext hj
  rfl

theorem keptHeight_le_layerHeight (lay : Layer) : keptHeight lay ≤ layerHeight lay := by
  unfold keptHeight
  split
  · rename_i h
    have := keptHeight_top_le
    rw [keptHeight_top_eq] at this
    have hl : layerHeight lay = maxLayerHeight := by unfold layerHeight; rw [ite_eq_left h]
    have hb : heightBelow lay = lowerHeight * (numLayers - 1) := by
      unfold heightBelow; rw [h]; rfl
    rw [hl, hb]
    exact this
  · exact le_rfl

theorem layerHeight_le_32 (lay : Layer) : layerHeight lay ≤ 32 :=
  (layerHeight_le lay).trans maxLayerHeight_le_32

theorem layerHeight_lt_shakeSlots (lay : Layer) : layerHeight lay < shakeSlots := by
  have h := layerHeight_le_32 lay
  have h36 : numChains ≤ shakeSlots := le_max_left _ _
  have := numChains_eq
  omega

/-! ## Where a node is hashed -/

/-- Where a node of a key is hashed: a SHAKE256 derivation from the seed at a derivation address,
read to some length, or a tweakable Keccak-256 hash at an address. -/
inductive Site where
  | derive (read : ShakeRead) (dom : KeygenDomain)
  | tweak (dom : HashDomain)

/-- Where a node of a key is hashed. -/
def Ix.site : Ix → Site
  | .inl (.wsec key) => .derive .chains (.ots key.lay key.treeIx key.leafIx)
  | .inl (.step key i pos) => .tweak (.chain key.lay key.treeIx key.leafIx i pos)
  | .inl (.wpk key) => .tweak (.leaf key.lay key.treeIx key.leafIx)
  | .inl (.enc key _) => .tweak (.encoding key.lay key.treeIx key.leafIx)
  | .inl (.node lay tree z i) => .tweak (.node lay (treeIx lay tree) (z.val + 1) i.val)
  | .inl (.spine s) =>
    .tweak (.node topLayer Concrete.rootTree (keptHeight topLayer + s.val + 1) 0)
  | .inl .sur => .derive .surrogates .surrogates
  | .inr (.fsec idx κ) => .derive .leaves (.fors idx κ)
  | .inr (.fleaf idx κ j) => .tweak (.forsLeaf idx κ j)
  | .inr (.fnode idx κ lv j) =>
    .tweak (.forsNode idx κ lv
      ⟨j.val, j.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩)
  | .inr (.froots idx) => .tweak (.forsRoots idx)

theorem Ix.kind_of_tweak {i : Ix} {dom : HashDomain} (h : i.site = .tweak dom) : i.kind = .keccak := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | simp [Ix.site] at h

theorem Ix.kind_of_derive {i : Ix} {read : ShakeRead} {dom : KeygenDomain}
    (h : i.site = .derive read dom) : i.kind = .secrets := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | simp [Ix.site] at h

/-- A node is a Keccak-256 node exactly when it is hashed at an address. -/
theorem Ix.exists_tweak {i : Ix} (h : i.kind = .keccak) : ∃ dom, i.site = .tweak dom := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | exact ⟨_, rfl⟩ | simp [Ix.kind] at h

/-- A node is a derivation of secrets exactly when it is hashed at a derivation address. -/
theorem Ix.exists_derive {i : Ix} (h : i.kind = .secrets) :
    ∃ read dom, i.site = .derive read dom := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | exact ⟨_, _, rfl⟩ | simp [Ix.kind] at h

theorem Ix.kind_ne_keys (i : Ix) : i.kind ≠ .keys := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;> simp [Ix.kind]

/-- No node of a key is hashed at the address of the key derivation. -/
theorem Ix.derive_ne_keys {i : Ix} {read : ShakeRead} {dom : KeygenDomain}
    (h : i.site = .derive read dom) : dom ≠ .keys := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    simp only [Ix.site, Site.derive.injEq, reduceCtorEq] at h <;>
    (obtain ⟨-, rfl⟩ := h; simp)

/-- The derivations of a key have different addresses. -/
theorem Ix.eq_of_derive {i j : Ix} {read read' : ShakeRead} {dom : KeygenDomain}
    (hi : i.site = .derive read dom) (hj : j.site = .derive read' dom) : i = j := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    simp only [Ix.site, Site.derive.injEq, reduceCtorEq] at hi <;>
    obtain ⟨-, rfl⟩ := hi <;>
    rcases j with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    simp only [Ix.site, Site.derive.injEq, reduceCtorEq, KeygenDomain.ots.injEq,
      KeygenDomain.fors.injEq, and_false] at hj
  · obtain ⟨-, hl, ht, hf⟩ := hj
    rw [KeyAt.eq_of_ix hl.symm ht.symm hf.symm]
  · rfl
  · obtain ⟨-, rfl, rfl⟩ := hj
    rfl

/-- The address of a Keccak-256 node is in range. -/
theorem Ix.inRange {i : Ix} {dom : HashDomain} (h : i.site = .tweak dom) : dom.InRange := by
  rcases i with (_ | _ | _ | _ | ⟨lay, tree, z, n⟩ | s | _) | (_ | _ | ⟨idx, κ, lv, j⟩ | _) <;>
    simp only [Ix.site, Site.tweak.injEq, reduceCtorEq] at h <;> subst h <;>
    try exact (trivial : True)
  · have hz := z.isLt
    have hk := keptHeight_le_layerHeight lay
    have h32 := layerHeight_le_32 lay
    have hn : n.val < 2 ^ 32 := n.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨by omega, hn⟩
  · have hs := s.isLt
    have h32 := layerHeight_le_32 topLayer
    exact ⟨by omega, by decide⟩
  · exact j.isLt

/-- **Keccak-256 nodes at one address are one node, or two encodings of one key.** -/
theorem Ix.eq_of_tweak {i j : Ix} {dom : HashDomain} (hi : i.site = .tweak dom)
    (hj : j.site = .tweak dom) : i = j ∨ ∃ key c c', i = .inl (.enc key c) ∧ j = .inl (.enc key c') := by
  rcases i with (_ | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (_ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx) <;>
    simp only [Ix.site, Site.tweak.injEq, reduceCtorEq] at hi <;> subst hi <;>
    rcases j with (_ | ⟨key', ci', pos'⟩ | key' | ⟨key', c'⟩ | ⟨lay', tree', z', n'⟩ | s' | _) |
      (_ | ⟨idx', κ', l'⟩ | ⟨idx', κ', lv', l'⟩ | idx') <;>
    simp only [Ix.site, Site.tweak.injEq, reduceCtorEq, HashDomain.chain.injEq,
      HashDomain.leaf.injEq, HashDomain.node.injEq, HashDomain.encoding.injEq,
      HashDomain.forsLeaf.injEq, HashDomain.forsNode.injEq, HashDomain.forsRoots.injEq] at hj
  · obtain ⟨hl, ht, hf, rfl, rfl⟩ := hj
    obtain rfl := KeyAt.eq_of_ix hl ht hf
    exact Or.inl rfl
  · obtain ⟨hl, ht, hf⟩ := hj
    obtain rfl := KeyAt.eq_of_ix hl ht hf
    exact Or.inl rfl
  · obtain ⟨hl, ht, hf⟩ := hj
    obtain rfl := KeyAt.eq_of_ix hl ht hf
    exact Or.inr ⟨key', c, c', rfl, rfl⟩
  · obtain ⟨rfl, ht, hz, hn⟩ := hj
    exact Or.inl (congrArg Sum.inl (HNode.node_eq_of_val rfl (congrArg Fin.val ht).symm
      (by omega) hn.symm))
  · exfalso
    obtain ⟨hl, -, hz, -⟩ := hj
    subst hl
    have := z.isLt
    omega
  · exfalso
    obtain ⟨hl, -, hz, -⟩ := hj
    subst hl
    have := z'.isLt
    omega
  · obtain ⟨-, -, hs, -⟩ := hj
    exact Or.inl (congrArg (fun s => Sum.inl (HNode.spine s)) (Fin.ext (by omega)))
  · obtain ⟨rfl, rfl, rfl⟩ := hj
    exact Or.inl rfl
  · obtain ⟨rfl, rfl, rfl, hl⟩ := hj
    exact Or.inl (congrArg Sum.inr (FNode.fnode_eq_of_val rfl rfl rfl
      (congrArg Fin.val hl).symm))
  · obtain rfl := hj
    exact Or.inl rfl

/-- Keccak-256 nodes whose addresses have the same fields are one node, or two encodings of one
key. -/
theorem Ix.eq_of_fields {i j : Ix} {dom dom' : HashDomain} (hi : i.site = .tweak dom)
    (hj : j.site = .tweak dom') (h : hashDomainFields dom = hashDomainFields dom') :
    i = j ∨ ∃ key c c', i = .inl (.enc key c) ∧ j = .inl (.enc key c') := by
  obtain rfl := Security.hashFields_injective (Ix.inRange hi) (Ix.inRange hj) h
  exact Ix.eq_of_tweak hi hj

/-! ## Layer arithmetic -/

theorem heightBelow_add_layerHeight_le (lay : Layer) :
    heightBelow lay + layerHeight lay ≤ totalHeight := by
  have hlow := Params.lower_le
  have hd := lay.isLt
  unfold heightBelow layerHeight maxLayerHeight
  split
  · rename_i h0
    rw [h0, Nat.sub_zero]
    have hle : lowerHeight * (numLayers - 1) ≤ totalHeight :=
      (Nat.mul_le_mul_left lowerHeight (Nat.sub_le numLayers 1)).trans hlow
    rw [Nat.add_sub_cancel' hle]
  · have hmul : lowerHeight * (numLayers - 1 - lay.val) + lowerHeight =
        lowerHeight * (numLayers - 1 - lay.val + 1) := by rw [Nat.mul_succ]
    have hle : lowerHeight * (numLayers - 1 - lay.val + 1) ≤ lowerHeight * numLayers :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- The trees of the layer below a layer: one for every leaf of the layer. -/
theorem treeBits_succ (lay : Layer) (h : lay.val + 1 < numLayers) :
    treeBits ⟨lay.val + 1, h⟩ = treeBits lay + layerHeight lay := by
  have hle := heightBelow_add_layerHeight_le lay
  have hbelow : heightBelow ⟨lay.val + 1, h⟩ + layerHeight ⟨lay.val + 1, h⟩ = heightBelow lay := by
    unfold heightBelow layerHeight
    rw [ite_eq_right (by simp)]
    show lowerHeight * (numLayers - 1 - (lay.val + 1)) + lowerHeight =
      lowerHeight * (numLayers - 1 - lay.val)
    rw [← Nat.mul_succ]
    congr 1
    omega
  unfold treeBits
  omega

/-- The tree below a leaf of a key is a tree of the layer below. -/
theorem childTree_lt (key : KeyAt) (h : key.lay.val + 1 < numLayers) :
    (Concrete.childTree key.lay key.treeIx key.leafIx).val < 2 ^ treeBits ⟨key.lay.val + 1, h⟩ := by
  rw [treeBits_succ key.lay h, pow_add]
  have h1 := key.tree.isLt
  have h2 := key.leaf.isLt
  refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
  show key.tree.val * 2 ^ layerHeight key.lay + key.leaf.val < _
  calc key.tree.val * 2 ^ layerHeight key.lay + key.leaf.val
      < key.tree.val * 2 ^ layerHeight key.lay + 2 ^ layerHeight key.lay := by omega
    _ = (key.tree.val + 1) * 2 ^ layerHeight key.lay := by ring
    _ ≤ 2 ^ treeBits key.lay * 2 ^ layerHeight key.lay := Nat.mul_le_mul_right _ h1

theorem keptHeight_of_ne_top {lay : Layer} (h : lay.val ≠ 0) : keptHeight lay = layerHeight lay := by
  unfold keptHeight
  rw [ite_eq_right h]

/-! ## The payloads -/

/-- `n` zero bytes: the atom that stands for a node outside the structure of a key. Honest payloads
never contain it (`Ix.isPart_of_mem_atoms`). -/
def noAtom : Atom Ix := .const (List.replicate hashBytes 0)

/-- The first `n` bytes of the answer of a node. -/
def loAtom (i : Ix) : Atom Ix := .part i .lo

/-- Secret `j` of a derivation of secrets. -/
def secAtom (i : Ix) (j : ℕ) : Atom Ix := if h : j < shakeSlots then .part i (.sec ⟨j, h⟩) else noAtom

/-- The value of chain `i` of a key at a position: its start (a secret of the key's derivation) at
position `0`, the output of the step below otherwise. -/
def chainAtom (key : KeyAt) (i : ChainIndex) : ℕ → Atom Ix
  | 0 => secAtom (.inl (.wsec key)) i.val
  | pos + 1 => if h : pos < chainLength - 1 then loAtom (.inl (.step key i ⟨pos, h⟩)) else noAtom

/-- The leaf (WOTS+C public key) of a key. -/
def leafAtom (lay : Layer) (tree leaf : ℕ) : Atom Ix :=
  if h : tree < 2 ^ treeBits lay ∧ leaf < 2 ^ layerHeight lay then
    loAtom (.inl (.wpk ⟨lay, ⟨tree, h.1⟩, ⟨leaf, h.2⟩⟩))
  else noAtom

/-- Node `n` at a level of a tree: a leaf at level `0`. -/
def nodeAtom (lay : Layer) (tree : ℕ) : ℕ → ℕ → Atom Ix
  | 0, n => leafAtom lay tree n
  | z + 1, n =>
    if h : tree < 2 ^ treeBits lay ∧ z < keptHeight lay ∧ n < 2 ^ (layerHeight lay - (z + 1)) then
      loAtom (.inl (.node lay ⟨tree, h.1⟩ ⟨z, h.2.1⟩ ⟨n, h.2.2⟩))
    else noAtom

/-- Node `0` of the top tree `s` levels above the kept height: the root of the kept subtree at
`s = 0`, a spine node above. -/
def spineAtom : ℕ → Atom Ix
  | 0 => nodeAtom topLayer 0 (keptHeight topLayer) 0
  | s + 1 =>
    if h : s < layerHeight topLayer - keptHeight topLayer then loAtom (.inl (.spine ⟨s, h⟩))
    else noAtom

/-- Node `j` at a height of a FORS tree: a leaf at height `0`. -/
def fnodeAtom (idx : Index) (κ : FTree) : ℕ → ℕ → Atom Ix
  | 0, j => if h : j < 2 ^ forsHeight then loAtom (.inr (.fleaf idx κ ⟨j, h⟩)) else noAtom
  | lv + 1, j =>
    if h : lv < forsHeight ∧ j < 2 ^ (forsHeight - (lv + 1)) then
      loAtom (.inr (.fnode idx κ ⟨lv, h.1⟩ ⟨j, h.2⟩))
    else noAtom

/-- What a key signs: the root of the tree below its leaf, or the FORS key of the instance below its
leaf at the bottom layer. -/
def messageAtom (key : KeyAt) : Atom Ix :=
  if h : key.lay.val + 1 < numLayers then
    nodeAtom ⟨key.lay.val + 1, h⟩ (Concrete.childTree key.lay key.treeIx key.leafIx).val
      (layerHeight ⟨key.lay.val + 1, h⟩) 0
  else loAtom (.inr (.froots (Concrete.childTree key.lay key.treeIx key.leafIx)))

/-- The atoms of the payload of a node (none for a derivation, whose input is not a payload). -/
def Ix.atoms : Ix → List (Atom Ix)
  | .inl (.wsec _) => []
  | .inl (.step key i pos) => [chainAtom key i pos.val]
  | .inl (.wpk key) => List.ofFn fun i => chainAtom key i (chainLength - 1)
  | .inl (.enc key c) => [messageAtom key, .const (bytesBE 4 c)]
  | .inl (.node lay tree z n) =>
    [nodeAtom lay tree.val z.val (2 * n.val), nodeAtom lay tree.val z.val (2 * n.val + 1)]
  | .inl (.spine s) => [spineAtom s.val, secAtom (.inl .sur) s.val]
  | .inl .sur => []
  | .inr (.fsec _ _) => []
  | .inr (.fleaf idx κ j) => [secAtom (.inr (.fsec idx κ)) j.val]
  | .inr (.fnode idx κ lv j) =>
    [fnodeAtom idx κ lv.val (2 * j.val), fnodeAtom idx κ lv.val (2 * j.val + 1)]
  | .inr (.froots idx) => List.ofFn fun κ => fnodeAtom idx κ forsHeight 0

/-! ## The parts in which two users are told apart -/

/-- The number of secrets that a derivation's answer is read for: `v` for a WOTS+C key, `2^a` for a
FORS tree, `h - r` for the surrogates; none for a Keccak-256 node. -/
def Ix.secCount : Ix → ℕ
  | .inl (.wsec _) => numChains
  | .inl .sur => layerHeight topLayer - keptHeight topLayer
  | .inr (.fsec _ _) => 2 ^ forsHeight
  | _ => 0

/-- Whether a node is an encoding. -/
def Ix.isEnc : Ix → Bool
  | .inl (.enc _ _) => true
  | _ => false

/-- The parts in which two users with the same parameter are asked to differ: the first `n` bytes of
every Keccak-256 node that is not an encoding, and every secret that a derivation is read for. -/
def sepPart (i : Ix) : Tag → Bool
  | .lo => i.kind == .keccak && !i.isEnc
  | .sec j => decide (j.val < i.secCount)
  | _ => false

/-- The parts in which two users with the same parameter are asked to differ. -/
def sep : Finset (Ix × Tag) := Finset.univ.filter fun it => sepPart it.1 it.2 = true

theorem mem_sep {i : Ix} {t : Tag} : (i, t) ∈ sep ↔ sepPart i t = true := by
  simp [sep]

theorem Ix.kind_of_secCount {i : Ix} (h : 0 < i.secCount) : i.kind = .secrets := by
  rcases i with (_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | simp [Ix.secCount] at h

/-- The parts of `sep` are `n` bytes wide. -/
theorem width_of_sepPart {i : Ix} {t : Tag} (h : sepPart i t = true) :
    kindWidth i.kind t = digestBits := by
  cases t with
  | lo =>
    simp only [sepPart, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rw [h.1]
    rfl
  | sec j =>
    simp only [sepPart, decide_eq_true_eq] at h
    rw [Ix.kind_of_secCount (by omega)]
    rfl
  | _ => simp [sepPart] at h

theorem sepPart_lo {i : Ix} (hk : i.kind = .keccak) (he : i.isEnc = false) : sepPart i .lo = true := by
  simp [sepPart, hk, he]

/-! ## Ranks: a payload is made of parts of nodes of smaller rank -/

/-- The ranks below those of the hypertree: the FORS nodes. -/
def rankBase : ℕ := forsHeight + 3

/-- The ranks of the nodes of a layer of the hypertree lie in a block of this size. -/
def rankBlock : ℕ := chainLength + maxLayerHeight + 3

/-- The first rank of a layer: the lower the layer, the smaller. -/
def layerRank (lay : Layer) : ℕ := rankBase + (numLayers - 1 - lay.val) * rankBlock

/-- The rank of a node. -/
def Ix.rank : Ix → ℕ
  | .inl (.wsec _) => 0
  | .inl (.step key _ pos) => layerRank key.lay + 1 + pos.val
  | .inl (.wpk key) => layerRank key.lay + chainLength
  | .inl (.enc key _) => layerRank key.lay
  | .inl (.node lay _ z _) => layerRank lay + chainLength + 1 + z.val
  | .inl (.spine s) => layerRank topLayer + chainLength + 1 + keptHeight topLayer + s.val
  | .inl .sur => 0
  | .inr (.fsec _ _) => 0
  | .inr (.fleaf _ _ _) => 1
  | .inr (.fnode _ _ lv _) => lv.val + 2
  | .inr (.froots _) => forsHeight + 2

/-! ## What the atoms are -/

theorem noAtom_ne_part (j : Ix) (t : Tag) : noAtom ≠ Atom.part j t := by
  simp [noAtom]

theorem length_noAtom : (noAtom : Atom Ix).length = hashBytes := by
  simp [noAtom, Atom.length]

theorem secAtom_part {i j : Ix} {n : ℕ} {t : Tag} (h : secAtom i n = .part j t) :
    j = i ∧ ∃ hn : n < shakeSlots, t = .sec ⟨n, hn⟩ := by
  unfold secAtom at h
  split at h
  · rename_i hn
    simp only [Atom.part.injEq] at h
    exact ⟨h.1.symm, hn, h.2.symm⟩
  · exact absurd h (noAtom_ne_part j t)

theorem length_secAtom (i : Ix) (n : ℕ) : (secAtom i n).length = hashBytes := by
  unfold secAtom
  split
  · rfl
  · exact length_noAtom

theorem secAtom_eq {i : Ix} {n : ℕ} (hn : n < shakeSlots) : secAtom i n = .part i (.sec ⟨n, hn⟩) := by
  unfold secAtom
  rw [dite_eq_left hn]

/-- The parts that the chain atoms read, and their ranks. -/
theorem chainAtom_part {key : KeyAt} {i : ChainIndex} {pos : ℕ} {j : Ix} {t : Tag}
    (h : chainAtom key i pos = .part j t) :
    sepPart j t = true ∧ j.rank < layerRank key.lay + 1 + pos := by
  cases pos with
  | zero =>
    obtain ⟨rfl, hn, rfl⟩ := secAtom_part h
    exact ⟨by simp [sepPart, Ix.secCount], by simp [Ix.rank]⟩
  | succ pos =>
    simp only [chainAtom] at h
    split at h
    · simp only [loAtom, Atom.part.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp only [Ix.rank]; omega⟩
    · exact absurd h (noAtom_ne_part j t)

theorem length_chainAtom (key : KeyAt) (i : ChainIndex) (pos : ℕ) :
    (chainAtom key i pos).length = hashBytes := by
  cases pos with
  | zero => exact length_secAtom _ _
  | succ pos =>
    simp only [chainAtom]
    split
    · rfl
    · exact length_noAtom

theorem chainAtom_isPart (key : KeyAt) (i : ChainIndex) {pos : ℕ} (hpos : pos ≤ chainLength - 1) :
    ∃ j t, chainAtom key i pos = .part j t := by
  cases pos with
  | zero => exact ⟨_, _, secAtom_eq (chain_lt_shakeSlots i)⟩
  | succ pos =>
    have h : pos < chainLength - 1 := by omega
    exact ⟨_, _, by simp only [chainAtom, dite_eq_left h, loAtom]; rfl⟩

theorem leafAtom_part {lay : Layer} {tree leaf : ℕ} {j : Ix} {t : Tag}
    (h : leafAtom lay tree leaf = .part j t) :
    sepPart j t = true ∧ j.rank = layerRank lay + chainLength := by
  unfold leafAtom at h
  split at h
  · simp only [loAtom, Atom.part.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · exact absurd h (noAtom_ne_part j t)

theorem nodeAtom_part {lay : Layer} {tree height n : ℕ} {j : Ix} {t : Tag}
    (h : nodeAtom lay tree height n = .part j t) :
    sepPart j t = true ∧ j.rank = layerRank lay + chainLength + height := by
  cases height with
  | zero => exact leafAtom_part h
  | succ z =>
    simp only [nodeAtom] at h
    split at h
    · simp only [loAtom, Atom.part.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp only [Ix.rank]; omega⟩
    · exact absurd h (noAtom_ne_part j t)

theorem length_nodeAtom (lay : Layer) (tree height n : ℕ) :
    (nodeAtom lay tree height n).length = hashBytes := by
  cases height with
  | zero =>
    simp only [nodeAtom, leafAtom]
    split
    · rfl
    · exact length_noAtom
  | succ z =>
    simp only [nodeAtom]
    split
    · rfl
    · exact length_noAtom

theorem nodeAtom_isPart {lay : Layer} {tree height n : ℕ} (htree : tree < 2 ^ treeBits lay)
    (hheight : height ≤ keptHeight lay) (hn : n < 2 ^ (layerHeight lay - height)) :
    ∃ j t, nodeAtom lay tree height n = .part j t := by
  cases height with
  | zero =>
    have h : tree < 2 ^ treeBits lay ∧ n < 2 ^ layerHeight lay := ⟨htree, by simpa using hn⟩
    exact ⟨_, _, by simp only [nodeAtom, leafAtom, dite_eq_left h, loAtom]; rfl⟩
  | succ z =>
    have h : tree < 2 ^ treeBits lay ∧ z < keptHeight lay ∧
        n < 2 ^ (layerHeight lay - (z + 1)) := ⟨htree, by omega, hn⟩
    exact ⟨_, _, by simp only [nodeAtom, dite_eq_left h, loAtom]; rfl⟩

theorem spineAtom_part {s : ℕ} {j : Ix} {t : Tag} (h : spineAtom s = .part j t) :
    sepPart j t = true ∧
      j.rank < layerRank topLayer + chainLength + 1 + keptHeight topLayer + s := by
  cases s with
  | zero =>
    obtain ⟨hsep, hrank⟩ := nodeAtom_part h
    exact ⟨hsep, by omega⟩
  | succ s =>
    simp only [spineAtom] at h
    split at h
    · simp only [loAtom, Atom.part.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp only [Ix.rank]; omega⟩
    · exact absurd h (noAtom_ne_part j t)

theorem length_spineAtom (s : ℕ) : (spineAtom s).length = hashBytes := by
  cases s with
  | zero => exact length_nodeAtom _ _ _ _
  | succ s =>
    simp only [spineAtom]
    split
    · rfl
    · exact length_noAtom

theorem fnodeAtom_part {idx : Index} {κ : FTree} {height n : ℕ} {j : Ix} {t : Tag}
    (h : fnodeAtom idx κ height n = .part j t) : sepPart j t = true ∧ j.rank = height + 1 := by
  cases height with
  | zero =>
    simp only [fnodeAtom] at h
    split at h
    · simp only [loAtom, Atom.part.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · exact absurd h (noAtom_ne_part j t)
  | succ lv =>
    simp only [fnodeAtom] at h
    split at h
    · simp only [loAtom, Atom.part.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · exact absurd h (noAtom_ne_part j t)

theorem length_fnodeAtom (idx : Index) (κ : FTree) (height n : ℕ) :
    (fnodeAtom idx κ height n).length = hashBytes := by
  cases height <;> simp only [fnodeAtom] <;> split <;> first | rfl | exact length_noAtom

theorem fnodeAtom_isPart (idx : Index) (κ : FTree) {height n : ℕ} (hheight : height ≤ forsHeight)
    (hn : n < 2 ^ (forsHeight - height)) : ∃ j t, fnodeAtom idx κ height n = .part j t := by
  cases height with
  | zero =>
    have h : n < 2 ^ forsHeight := by simpa using hn
    exact ⟨_, _, by simp only [fnodeAtom, dite_eq_left h, loAtom]; rfl⟩
  | succ lv =>
    have h : lv < forsHeight ∧ n < 2 ^ (forsHeight - (lv + 1)) := ⟨by omega, hn⟩
    exact ⟨_, _, by simp only [fnodeAtom, dite_eq_left h, loAtom]; rfl⟩

theorem layerRank_succ (lay : Layer) (h : lay.val + 1 < numLayers) :
    layerRank ⟨lay.val + 1, h⟩ + rankBlock = layerRank lay := by
  have e : numLayers - 1 - lay.val = numLayers - 1 - (lay.val + 1) + 1 := by omega
  show rankBase + (numLayers - 1 - (lay.val + 1)) * rankBlock + rankBlock =
    rankBase + (numLayers - 1 - lay.val) * rankBlock
  rw [e, Nat.succ_mul]
  omega

theorem messageAtom_part {key : KeyAt} {j : Ix} {t : Tag} (h : messageAtom key = .part j t) :
    sepPart j t = true ∧ j.rank < layerRank key.lay := by
  unfold messageAtom at h
  split at h
  · rename_i hlt
    obtain ⟨hsep, hrank⟩ := nodeAtom_part h
    refine ⟨hsep, ?_⟩
    have h1 := layerRank_succ key.lay hlt
    have h2 := layerHeight_le ⟨key.lay.val + 1, hlt⟩
    simp only [rankBlock] at h1
    omega
  · simp only [loAtom, Atom.part.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [Ix.rank, layerRank, rankBase]
    omega

theorem length_messageAtom (key : KeyAt) : (messageAtom key).length = hashBytes := by
  unfold messageAtom
  split
  · exact length_nodeAtom _ _ _ _
  · rfl

theorem messageAtom_isPart (key : KeyAt) : ∃ j t, messageAtom key = .part j t := by
  unfold messageAtom
  split
  · rename_i hlt
    refine nodeAtom_isPart (childTree_lt key hlt) ?_ (by simp)
    rw [keptHeight_of_ne_top (by simp)]
  · exact ⟨_, _, rfl⟩

/-! ## The atoms of a node -/

/-- **Every part that a payload reads is one of `sep`, of a node of smaller rank.** -/
theorem Ix.part_of_mem_atoms {i j : Ix} {t : Tag} (h : Atom.part j t ∈ i.atoms) :
    sepPart j t = true ∧ j.rank < i.rank := by
  rcases i with (_ | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (_ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx) <;>
    simp only [Ix.atoms, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at h
  · exact chainAtom_part h.symm
  · obtain ⟨ci, hci⟩ := h
    obtain ⟨hsep, hrank⟩ := chainAtom_part hci
    have := chainLength_ge
    exact ⟨hsep, hrank.trans_le (by simp only [Ix.rank]; omega)⟩
  · rcases h with h | h
    · obtain ⟨hsep, hrank⟩ := messageAtom_part h.symm
      exact ⟨hsep, hrank.trans_le (by simp only [Ix.rank]; omega)⟩
    · simp at h
  · rcases h with h | h <;>
    · obtain ⟨hsep, hrank⟩ := nodeAtom_part h.symm
      exact ⟨hsep, by rw [hrank]; simp only [Ix.rank]; omega⟩
  · rcases h with h | h
    · obtain ⟨hsep, hrank⟩ := spineAtom_part h.symm
      exact ⟨hsep, hrank.trans_le (by simp only [Ix.rank]; omega)⟩
    · obtain ⟨rfl, hn, rfl⟩ := secAtom_part h.symm
      have hs := s.isLt
      exact ⟨by simp [sepPart, Ix.secCount, hs], by simp only [Ix.rank]; omega⟩
  · obtain ⟨rfl, hn, rfl⟩ := secAtom_part h.symm
    exact ⟨by simp [sepPart, Ix.secCount], by simp [Ix.rank]⟩
  · rcases h with h | h <;>
    · obtain ⟨hsep, hrank⟩ := fnodeAtom_part h.symm
      exact ⟨hsep, by rw [hrank]; simp only [Ix.rank]; omega⟩
  · obtain ⟨κ, hκ⟩ := h
    obtain ⟨hsep, hrank⟩ := fnodeAtom_part hκ
    exact ⟨hsep, by rw [hrank]; simp only [Ix.rank]; omega⟩

/-- The parts that a payload reads are `n` bytes wide. -/
theorem Ix.width_of_mem_atoms {i j : Ix} {t : Tag} (h : Atom.part j t ∈ i.atoms) :
    kindWidth j.kind t = digestBits :=
  width_of_sepPart (Ix.part_of_mem_atoms h).1

/-- A node reads a part of a node of smaller rank. -/
theorem Ix.rank_atoms {i j : Ix} {t : Tag} (h : Atom.part j t ∈ i.atoms) : j.rank < i.rank :=
  (Ix.part_of_mem_atoms h).2

/-- **The payload of every Keccak-256 node reads a part of `sep`.** -/
theorem Ix.exists_sep (i : Ix) (hi : i.kind = .keccak) :
    ∃ j t, Atom.part j t ∈ i.atoms ∧ (j, t) ∈ sep := by
  suffices h : ∃ j t, Atom.part j t ∈ i.atoms by
    obtain ⟨j, t, hj⟩ := h
    exact ⟨j, t, hj, mem_sep.mpr (Ix.part_of_mem_atoms hj).1⟩
  have hc := chainLength_ge
  have hv : 0 < numChains := by have := numChains_eq; omega
  rcases i with (_ | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (_ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx) <;>
    simp only [Ix.kind, reduceCtorEq] at hi
  · obtain ⟨j, t, h⟩ := chainAtom_isPart key ci (pos := pos.val) (by have := pos.isLt; omega)
    exact ⟨j, t, by simp [Ix.atoms, h]⟩
  · obtain ⟨j, t, h⟩ := chainAtom_isPart key ⟨0, hv⟩ (pos := chainLength - 1) le_rfl
    exact ⟨j, t, by rw [← h]; exact List.mem_ofFn.mpr ⟨⟨0, hv⟩, rfl⟩⟩
  · obtain ⟨j, t, h⟩ := messageAtom_isPart key
    exact ⟨j, t, by simp [Ix.atoms, h]⟩
  · have hz := z.isLt
    obtain ⟨j, t, h⟩ := nodeAtom_isPart (lay := lay) (tree := tree.val) (height := z.val)
      (n := 2 * n.val) tree.isLt hz.le
      (Nat.lt_of_succ_lt (Security.child_index_bound (by
        have := keptHeight_le_layerHeight lay; omega) n.isLt))
    exact ⟨j, t, by simp [Ix.atoms, h]⟩
  · have hs : s.val < shakeSlots := by
      have := s.isLt; have := layerHeight_lt_shakeSlots topLayer; omega
    exact ⟨.inl .sur, .sec ⟨s.val, hs⟩, by simp [Ix.atoms, secAtom_eq hs]⟩
  · exact ⟨.inr (.fsec idx κ), .sec ⟨l.val, leaf_lt_shakeSlots l⟩,
      by simp [Ix.atoms, secAtom_eq (leaf_lt_shakeSlots l)]⟩
  · obtain ⟨j, t, h⟩ := fnodeAtom_isPart idx κ (height := lv.val) (n := 2 * l.val)
      lv.isLt.le (Nat.lt_of_succ_lt (Security.child_index_bound lv.isLt l.isLt))
    exact ⟨j, t, by simp [Ix.atoms, h]⟩
  · have hk := Params.forsTrees_pos
    have ha := Params.forsHeight_ge
    obtain ⟨j, t, h⟩ := fnodeAtom_isPart idx ⟨0, hk⟩ (height := forsHeight) (n := 0) le_rfl
      (by simp)
    exact ⟨j, t, by rw [← h]; exact List.mem_ofFn.mpr ⟨⟨0, hk⟩, rfl⟩⟩

/-- The payload of a node at an address has the honest length of the address. -/
theorem Ix.atomsLength_eq {i : Ix} {dom : HashDomain} (h : i.site = .tweak dom) :
    atomsLength i.atoms = honestLength dom := by
  rcases i with (_ | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (_ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx) <;>
    simp only [Ix.site, Site.tweak.injEq, reduceCtorEq] at h <;> subst h
  · simp [Ix.atoms, honestLength, length_chainAtom]
  · simp only [Ix.atoms, honestLength]
    rw [atomsLength_eq_mul (n := hashBytes), List.length_ofFn]
    intro atom hatom
    obtain ⟨ci, rfl⟩ := List.mem_ofFn.mp hatom
    exact length_chainAtom _ _ _
  · simp only [Ix.atoms, honestLength, atomsLength_cons, atomsLength_nil, length_messageAtom]
    simp only [Atom.length, Nat.add_zero]
    rw [show (bytesBE 4 c).length = 4 from bytesBE_length 4 c]
  · simp only [Ix.atoms, honestLength, atomsLength_cons, atomsLength_nil, length_nodeAtom]
    omega
  · simp only [Ix.atoms, honestLength, atomsLength_cons, atomsLength_nil, length_spineAtom,
      length_secAtom]
    omega
  · simp [Ix.atoms, honestLength, length_secAtom]
  · simp only [Ix.atoms, honestLength, atomsLength_cons, atomsLength_nil, length_fnodeAtom]
    omega
  · simp only [Ix.atoms, honestLength]
    rw [atomsLength_eq_mul (n := hashBytes), List.length_ofFn]
    intro atom hatom
    obtain ⟨κ, rfl⟩ := List.mem_ofFn.mp hatom
    exact length_fnodeAtom _ _ _ _

/-! ## What a fresh answer must not be -/

/-- Level `L` and index `n` of the top tree, off the spine, from the kept height (and level `1`) up to
below the root. The honest key hashes none of these; their sibling on the spine's side is a
surrogate. -/
def OffSpine (L n : ℕ) : Prop :=
  1 ≤ L ∧ keptHeight topLayer ≤ L ∧ L < layerHeight topLayer ∧ n ≠ 0

instance (L n : ℕ) : Decidable (OffSpine L n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- An address of the top tree off the spine. -/
def OffSpineAt (dom : HashDomain) : Prop :=
  ∃ L n, dom = .node topLayer Concrete.rootTree L n ∧ OffSpine L n

theorem offSpine_lt_shakeSlots {L n : ℕ} (h : OffSpine L n) : L - keptHeight topLayer < shakeSlots := by
  have := layerHeight_lt_shakeSlots topLayer
  have := h.2.2.1
  omega

theorem offSpine_lt_secCount {L n : ℕ} (h : OffSpine L n) :
    L - keptHeight topLayer < layerHeight topLayer - keptHeight topLayer := by
  have := h.2.1
  have := h.2.2.1
  omega

/-- The part that a fresh answer to a tweakable input at an address must not have as its first `n`
bytes, if any: the first `n` bytes of the node at the address, for every node but an encoding (and
for the top tree's nodes at the kept height off the spine); for an address of the top tree off the
spine, the surrogate of its level. -/
def aim : HashDomain → Option (Ix × Tag)
  | .chain lay tree leaf i pos =>
    if h : tree.val < 2 ^ treeBits lay ∧ leaf.val < 2 ^ layerHeight lay then
      some (.inl (.step ⟨lay, ⟨tree.val, h.1⟩, ⟨leaf.val, h.2⟩⟩ i pos), .lo)
    else none
  | .leaf lay tree leaf =>
    if h : tree.val < 2 ^ treeBits lay ∧ leaf.val < 2 ^ layerHeight lay then
      some (.inl (.wpk ⟨lay, ⟨tree.val, h.1⟩, ⟨leaf.val, h.2⟩⟩), .lo)
    else none
  | .node lay tree L n =>
    if hoff : lay = topLayer ∧ tree = Concrete.rootTree ∧ OffSpine L n then
      some (.inl .sur, .sec ⟨L - keptHeight topLayer, offSpine_lt_shakeSlots hoff.2.2⟩)
    else if hs : lay = topLayer ∧ tree = Concrete.rootTree ∧ keptHeight topLayer < L ∧
        L ≤ layerHeight topLayer ∧ n = 0 then
      some (.inl (.spine ⟨L - keptHeight topLayer - 1, by omega⟩), .lo)
    else if hn : 1 ≤ L ∧ L - 1 < keptHeight lay ∧ tree.val < 2 ^ treeBits lay ∧
        n < 2 ^ (layerHeight lay - (L - 1 + 1)) then
      some (.inl (.node lay ⟨tree.val, hn.2.2.1⟩ ⟨L - 1, hn.2.1⟩ ⟨n, hn.2.2.2⟩), .lo)
    else none
  | .encoding .. => none
  | .forsLeaf idx κ j => some (.inr (.fleaf idx κ j), .lo)
  | .forsNode idx κ lv j =>
    if h : j.val < 2 ^ (forsHeight - (lv.val + 1)) then
      some (.inr (.fnode idx κ lv ⟨j.val, h⟩), .lo)
    else none
  | .forsRoots idx => some (.inr (.froots idx), .lo)

/-- An encoding aims at nothing. -/
theorem aim_encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    aim (.encoding lay tree leaf) = none := rfl

/-- **An address off the spine aims at the surrogate of its level.** -/
theorem aim_offSpine {L n : ℕ} (h : OffSpine L n) :
    aim (.node topLayer Concrete.rootTree L n) =
      some (.inl .sur, .sec ⟨L - keptHeight topLayer, offSpine_lt_shakeSlots h⟩) := by
  rw [aim, dite_eq_left ⟨rfl, rfl, h⟩]

/-- **The address of a node aims at the node's first `n` bytes**, unless the node is an encoding or
the address is off the spine. -/
theorem aim_of_site {i : Ix} {dom : HashDomain} (h : i.site = .tweak dom) (he : i.isEnc = false)
    (hoff : ¬ OffSpineAt dom) : aim dom = some (i, .lo) := by
  rcases i with (_ | ⟨key, ci, pos⟩ | key | ⟨key, c⟩ | ⟨lay, tree, z, n⟩ | s | _) |
      (_ | ⟨idx, κ, l⟩ | ⟨idx, κ, lv, l⟩ | idx) <;>
    simp only [Ix.site, Site.tweak.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [Ix.isEnc, Bool.true_eq_false] at he
  · simp only [aim]
    rw [dite_eq_left ⟨key.tree.isLt, key.leaf.isLt⟩]
    rfl
  · simp only [aim]
    rw [dite_eq_left ⟨key.tree.isLt, key.leaf.isLt⟩]
    rfl
  · have hz := z.isLt
    have hno : ¬ (lay = topLayer ∧ treeIx lay tree = Concrete.rootTree ∧ OffSpine (z.val + 1) n.val) :=
      fun ⟨hl, ht, ho⟩ => by subst hl; exact hoff ⟨_, _, by rw [ht], ho⟩
    have hns : ¬ (lay = topLayer ∧ treeIx lay tree = Concrete.rootTree ∧
        keptHeight topLayer < z.val + 1 ∧ z.val + 1 ≤ layerHeight topLayer ∧ n.val = 0) := by
      rintro ⟨rfl, -, hlt, -, -⟩
      omega
    have hn : 1 ≤ z.val + 1 ∧ z.val + 1 - 1 < keptHeight lay ∧ (treeIx lay tree).val < 2 ^ treeBits lay ∧
        n.val < 2 ^ (layerHeight lay - (z.val + 1 - 1 + 1)) :=
      ⟨by omega, by omega, tree.isLt, n.isLt⟩
    rw [aim, dite_eq_right hno, dite_eq_right hns, dite_eq_left hn]
    exact congrArg (fun b => some (Sum.inl b, Tag.lo))
      (HNode.node_eq_of_val rfl rfl (by simp) rfl)
  · have hs := s.isLt
    have hno : ¬ (topLayer = topLayer ∧ Concrete.rootTree = Concrete.rootTree ∧
        OffSpine (keptHeight topLayer + s.val + 1) 0) :=
      fun ⟨_, _, ho⟩ => ho.2.2.2 rfl
    have hsp : topLayer = topLayer ∧ Concrete.rootTree = Concrete.rootTree ∧
        keptHeight topLayer < keptHeight topLayer + s.val + 1 ∧
        keptHeight topLayer + s.val + 1 ≤ layerHeight topLayer ∧ (0 : ℕ) = 0 :=
      ⟨rfl, rfl, by omega, by omega, rfl⟩
    rw [aim, dite_eq_right hno, dite_eq_left hsp]
    exact congrArg (fun s => some (Sum.inl (HNode.spine s), Tag.lo)) (Fin.ext (by simp; omega))
  · rfl
  · simp only [aim]
    rw [dite_eq_left l.isLt]
  · rfl

/-- **What an address aims at**: the first `n` bytes of the non-encoding node at the address (not
off the spine), or the surrogate of the level of an address off the spine. -/
theorem aim_eq_some {dom : HashDomain} {j : Ix} {t : Tag} (h : aim dom = some (j, t)) :
    (j.site = .tweak dom ∧ t = .lo ∧ j.isEnc = false ∧ ¬ OffSpineAt dom) ∨
      ∃ L n, dom = .node topLayer Concrete.rootTree L n ∧ OffSpine L n ∧ j = .inl .sur ∧
        ∃ hL : L - keptHeight topLayer < shakeSlots, t = .sec ⟨L - keptHeight topLayer, hL⟩ := by
  have hnot : ∀ d : HashDomain, (∀ L n, d = .node topLayer Concrete.rootTree L n → ¬ OffSpine L n) →
      ¬ OffSpineAt d := fun d hd ⟨L, n, he, ho⟩ => hd L n he ho
  cases dom with
  | chain lay tree leaf ci pos =>
    simp only [aim] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl, hnot _ fun _ _ he => absurd he (by simp)⟩
    · simp at h
  | leaf lay tree leaf =>
    simp only [aim] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl, hnot _ fun _ _ he => absurd he (by simp)⟩
    · simp at h
  | node lay tree L n =>
    simp only [aim] at h
    split at h
    · rename_i hoff
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl, ho⟩ := hoff
      exact Or.inr ⟨L, n, rfl, ho, rfl, _, rfl⟩
    · rename_i hoff
      have hno : ¬ OffSpineAt (.node lay tree L n) := by
        rintro ⟨L', n', he, ho⟩
        simp only [HashDomain.node.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact hoff ⟨rfl, rfl, ho⟩
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl, h1, h2, rfl⟩ := hs
        refine Or.inl ⟨?_, rfl, rfl, hno⟩
        simp only [Ix.site, Site.tweak.injEq, HashDomain.node.injEq, true_and, and_true]
        show keptHeight topLayer + (L - keptHeight topLayer - 1) + 1 = L
        omega
      · split at h
        · rename_i hn
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine Or.inl ⟨?_, rfl, rfl, hno⟩
          simp only [Ix.site, Site.tweak.injEq, HashDomain.node.injEq, true_and, and_true]
          exact ⟨rfl, by omega⟩
        · simp at h
  | encoding lay tree leaf => simp [aim] at h
  | forsLeaf idx κ l =>
    simp only [aim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, hnot _ fun _ _ he => absurd he (by simp)⟩
  | forsNode idx κ lv l =>
    simp only [aim] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, rfl, rfl, hnot _ fun _ _ he => absurd he (by simp)⟩
    · simp at h
  | forsRoots idx =>
    simp only [aim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl, rfl, hnot _ fun _ _ he => absurd he (by simp)⟩

/-- The part that an address aims at is one of `sep`. -/
theorem sepPart_of_aim {dom : HashDomain} {j : Ix} {t : Tag} (h : aim dom = some (j, t)) :
    sepPart j t = true := by
  rcases aim_eq_some h with ⟨hs, rfl, he, -⟩ | ⟨L, n, -, ho, rfl, hL, rfl⟩
  · exact sepPart_lo (Ix.kind_of_tweak hs) he
  · exact decide_eq_true (offSpine_lt_secCount ho)

/-- The part that an address aims at is `n` bytes wide. -/
theorem width_of_aim {dom : HashDomain} {j : Ix} {t : Tag} (h : aim dom = some (j, t)) :
    kindWidth j.kind t = digestBits :=
  width_of_sepPart (sepPart_of_aim h)

end leanSphincs.MultiUser.Core

end
