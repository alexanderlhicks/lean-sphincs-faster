module

public import Fast.ForsTree
public import Proof.Fast.Fors

@[expose] public section

namespace leanSphincs.Fast.Fors

open Spec FastKeccak

private def pairs (level : ParentLevel) : Nat → List Node → List Node
  | i, a :: b :: xs => digestNode (permute (level.block i a b)) :: pairs level (i + 1) xs
  | _, _ => []

attribute [local irreducible] digestNode permute ParentLevel.block in
private theorem pairs_eq (level : ParentLevel) (i : Nat) (xs : List Node) :
    pairs level i xs = (List.range (xs.length / 2)).map fun j ↦
      digestNode (permute (level.block (i + j) (xs.getD (2 * j) ⟨0, 0, 0⟩)
        (xs.getD (2 * j + 1) ⟨0, 0, 0⟩))) := by
  induction i, xs using pairs.induct with
  | case1 i a b xs ih =>
    rw [pairs, ih, List.length_cons, List.length_cons,
      show (xs.length + 1 + 1) / 2 = xs.length / 2 + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    apply congrArg (List.cons _)
    apply List.map_congr_left
    intro j _
    dsimp only [Function.comp_apply]
    rw [show i + 1 + j = i + j.succ by omega, show 2 * j.succ = 2 * j + 2 by omega]
    rfl
  | case2 xs i h =>
    match xs with
    | [] | [_] => simp [pairs]
    | _ :: _ :: _ => exact False.elim (h _ _ _ rfl)

private theorem getD_eq (xs : List Node) (i : Nat) (x : Node) :
    xs.toArray.getD i x = xs.getD i x := by
  simp [Array.getD, List.getD_eq_getElem?_getD, getElem?_def]
  split <;> rfl

private theorem pairs_zero (level : ParentLevel) (xs : List Node) :
    pairs level 0 xs = parentLevel level xs.toArray := by
  simp only [pairs_eq, parentLevel_eq, List.size_toArray, Nat.zero_add, getD_eq]

private theorem row_cons (input : LeafInput) (start : Nat) (a b : Four Node) (xs : List (Four Node)) :
    row input start (a :: b :: xs) =
      let v := children input start a b
      Chain8.prepend v.lo (Chain8.prepend v.hi (row input (start + 8) xs)) := by
  cases input <;> rfl

/-- Replacing one complete row preserves the parent addresses, the optional
sibling (even for out-of-range indices), and the shape needed by the next row. -/
private theorem reduceRow_eq (input : LeafInput) (level : ParentLevel) (i j : Nat)
    (xs : List (Four Node)) (h : xs.length % 4 = 0) :
    let ys := row input (2 * i) xs
    let out := reduceRow input level i j xs
    nodes out.1 = pairs level i ys ∧ out.2 = ys[j]? ∧ out.1.length = xs.length / 2 := by
  induction i, j, xs using reduceRow.induct input level with
  | case1 i j a b c d rest ih =>
    simp only [List.length_cons] at h
    specialize ih (by omega)
    rw [show 2 * (i + 8) = 2 * i + 8 + 8 by omega] at ih
    rw [reduceRow, row_cons, row_cons, hashEight_eq]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [nodes, nodes, ih.1]
      rfl
    · match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | k + 16 =>
        rw [ite_eq_right (by omega)]
        exact ih.2.1
    · simp only [List.length_cons, ih.2.2]
      omega
  | case2 xs i j hxs =>
    match xs with
    | [] => cases input <;> simp [reduceRow, row, nodes, pairs, leaves]
    | [_] | [_, _] | [_, _, _] => contradiction
    | _ :: _ :: _ :: _ :: _ => exact False.elim (hxs _ _ _ _ _ rfl)

private theorem merkle_cons (level : Nat → ParentLevel) (h : Nat) (low : Array Node) :
    merkleNodes level (h + 1) low =
      low :: merkleNodes (fun k ↦ level (k + 1)) h (parentLevel (level 1) low).toArray := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [merkleNodes, ih, merkleNodes.eq_2 (fun k ↦ level (k + 1)) _ h]
    have last (f : Nat → ParentLevel) (x : Array Node) :
        (low :: merkleNodes f h x).getLastD #[] = (merkleNodes f h x).getLastD #[] := by
      rw [List.getLastD_cons]
      cases h <;> simp [List.getLastD_eq_getLast?, merkleNodes]
    rw [last]
    rfl

private theorem opening_succ (level : Nat → ParentLevel) (pick : Nat → Nat)
    (h : Nat) (xs : List Node) :
    opening level pick (h + 1) xs.toArray =
      let tail := opening (fun k ↦ level (k + 1)) (fun k ↦ pick (k + 1)) h
        (parentLevel (level 1) xs.toArray).toArray
      (tail.1, (xs[pick 0]?.map writeNode).getD [] ++ tail.2) := by
  simp only [opening, merkle_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, List.flatten_cons, nodeAt, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.getElem?_toArray]

/-- Each induction step peels off the bottom row of the full Merkle tree. -/
theorem build_eq (level : Nat → ParentLevel) (pick : Nat → Nat) (n : Nat)
    (input : LeafInput) (groups : List (Four Node)) (h : groups.length = 2 ^ (n + 1)) :
    build level pick n input groups = opening level pick (n + 3) (row input 0 groups).toArray := by
  induction n generalizing level pick input groups with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ] at h
    obtain ⟨hp, hs, hl⟩ := reduceRow_eq input (level 1) 0 (pick 0) groups (by omega)
    rw [pairs_zero] at hp
    rw [build, opening_succ]
    dsimp only
    rw [ih _ _ none _ (by rw [Nat.pow_succ]; omega)]
    simp only [row, hp, hs, Nat.mul_zero]

theorem treeOpening_eq (level : Nat → ParentLevel) (pick : Nat → Nat)
    (input : LeafInput) (groups : List (Four Node)) :
    treeOpening level pick input groups = opening level pick A (row input 0 groups).toArray := by
  unfold treeOpening
  split
  · exact build_eq level pick (A - 3) input groups ‹_›
  · rfl

end leanSphincs.Fast.Fors
