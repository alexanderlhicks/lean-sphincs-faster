module

public import Proof.Fast.Tree

@[expose] public section

/-! A Merkle tree is the tree over its subtree roots, with each subtree the tree over a slice of
the leaves. `merkleNodes` builds a tree level by level. `treeNode` gives one node by its
recursive definition, and the lemmas here relate the two and split a tree into subtrees. -/

namespace leanSphincs.Fast

open Spec FastKeccak

/-- Node `j` of level `z` of the tree over `leaf`. -/
def treeNode (lv : Nat → ParentLevel) (leaf : Nat → Node) : Nat → Nat → Node
  | 0, j => leaf j
  | z + 1, j => digestNode (permute ((lv (z + 1)).block j (treeNode lv leaf z (2 * j))
      (treeNode lv leaf z (2 * j + 1))))

theorem merkleNodes_length (lv : Nat → ParentLevel) (h : Nat) (leaves : Array Node) :
    (merkleNodes lv h leaves).length = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [merkleNodes, ih]

/-- Level `z` of `merkleNodes` holds the nodes of `treeNode`. -/
theorem merkleNodes_get (lv : Nat → ParentLevel) (h : Nat) (leaves : Array Node) :
    ∀ z ≤ h, ((merkleNodes lv h leaves).getD z #[]).size = leaves.size / 2 ^ z ∧
      ∀ j < leaves.size / 2 ^ z, ((merkleNodes lv h leaves).getD z #[])[j]? =
        some (treeNode lv (fun i ↦ leaves.getD i ⟨0, 0, 0⟩) z j) := by
  induction h with
  | zero =>
    intro z hz
    obtain rfl : z = 0 := by omega
    refine ⟨by simp [merkleNodes], fun j hj ↦ ?_⟩
    simp only [Nat.pow_zero, Nat.div_one] at hj
    simp [merkleNodes, treeNode, Array.getD, hj]
  | succ h ih =>
    intro z hz
    have hlen := merkleNodes_length lv h leaves
    rcases Nat.lt_or_eq_of_le hz with hz | rfl
    · rw [merkleNodes, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih z (by omega)
    · have hlast : (merkleNodes lv h leaves).getLastD #[] = (merkleNodes lv h leaves).getD h #[] := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen, List.getD_eq_getElem?_getD]
        rfl
      obtain ⟨hs, hg⟩ := ih h (Nat.le_refl h)
      rw [merkleNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, hlast, parentLevel_eq, List.size_toArray, List.length_map,
        List.length_range, hs, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      refine ⟨trivial, fun j hj ↦ ?_⟩
      have hj' : j < leaves.size / 2 ^ h / 2 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hj
      have h1 : 2 * j < leaves.size / 2 ^ h := by omega
      have h2 : 2 * j + 1 < leaves.size / 2 ^ h := by omega
      rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hj]
      simp only [Option.map_some, treeNode, Array.getD_eq_getD_getElem?, hg _ h1, hg _ h2,
        Option.getD_some]

/-- Node `j` of level `z` reads only leaves below `(j + 1) * 2 ^ z`. -/
theorem treeNode_congr (lv : Nat → ParentLevel) (f g : Nat → Node) (n : Nat)
    (hfg : ∀ i < n, f i = g i) : ∀ z j, (j + 1) * 2 ^ z ≤ n →
      treeNode lv f z j = treeNode lv g z j := by
  intro z
  induction z with
  | zero => intro j hj; exact hfg j (by simp at hj; omega)
  | succ z ih =>
    intro j hj
    have e : (2 * j + 1 + 1) * 2 ^ z = (j + 1) * 2 ^ (z + 1) := by
      rw [Nat.pow_succ, show 2 * j + 1 + 1 = (j + 1) * 2 by omega, Nat.mul_assoc,
        Nat.mul_comm 2 (2 ^ z)]
    have h2 : (2 * j + 1 + 1) * 2 ^ z ≤ n := by rw [e]; exact hj
    have h1 : (2 * j + 1) * 2 ^ z ≤ n :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h2
    simp only [treeNode, ih _ h1, ih _ h2]

/-- A subtree: the tree whose leaves are the `k`-th slice of `2 ^ m` leaves, at the addresses
the full tree gives that slice. -/
def subtreeLevel (lv : Nat → ParentLevel) (m k : Nat) (z : Nat) : ParentLevel :=
  ⟨(lv z).header, (lv z).base + k * 2 ^ (m - z)⟩

theorem treeNode_subtree (lv : Nat → ParentLevel) (leaf : Nat → Node) (m k : Nat) :
    ∀ z ≤ m, ∀ i, treeNode lv leaf z (k * 2 ^ (m - z) + i) =
      treeNode (subtreeLevel lv m k) (fun i ↦ leaf (k * 2 ^ m + i)) z i := by
  intro z
  induction z with
  | zero => intro _ i; rfl
  | succ z ih =>
    intro hz i
    have hp : 2 ^ (m - z) = 2 * 2 ^ (m - (z + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have e1 : 2 * (k * 2 ^ (m - (z + 1)) + i) = k * 2 ^ (m - z) + 2 * i := by
      rw [hp, Nat.mul_add, Nat.mul_left_comm]
    simp only [treeNode, e1, ih (by omega), ParentLevel.block, subtreeLevel, Nat.add_assoc]

/-- The levels above `m` are the tree over the nodes of level `m`. -/
theorem treeNode_top (lv : Nat → ParentLevel) (leaf : Nat → Node) (m : Nat) :
    ∀ z j, treeNode lv leaf (z + m) j =
      treeNode (fun z ↦ lv (z + m)) (treeNode lv leaf m) z j := by
  intro z
  induction z with
  | zero => intro j; simp [treeNode]
  | succ z ih =>
    intro j
    rw [show z + 1 + m = (z + m) + 1 by omega, treeNode, treeNode, ih, ih, Nat.add_right_comm z 1 m]

/-- `nodeAt` of a level holding the nodes of `treeNode`. -/
theorem nodeAt_tree (lv : Nat → ParentLevel) (h : Nat) (leaves : Array Node) (z j : Nat)
    (hz : z ≤ h) (hj : j < leaves.size / 2 ^ z) :
    nodeAt (merkleNodes lv h leaves) z j =
      writeNode (treeNode lv (fun i ↦ leaves.getD i ⟨0, 0, 0⟩) z j) := by
  rw [nodeAt, (merkleNodes_get lv h leaves z hz).2 j hj]
  rfl

end leanSphincs.Fast
