module

public import Fast.Fors

@[expose] public section

namespace leanSphincs.Fast.Fors

open Spec FastKeccak

/-- Only the first reduction takes secrets. Higher rows already contain hashes. -/
abbrev LeafInput := Option (Packed × Nat)

def row (input : LeafInput) (start : Nat) (groups : List (Four Node)) : List Node :=
  match input with
  | some (template, base) => leaves template base start groups
  | none => nodes groups

@[inline] def children (input : LeafInput) (start : Nat) (a b : Four Node) : Eight Node :=
  match input with
  | some (template, base) =>
    hashEight ⟨leafBlocks template base start a, leafBlocks template base (start + 4) b⟩
  | none => ⟨a, b⟩

@[inline] def parents (level : ParentLevel) (i : Nat) (v : Eight Node) : Four Packed :=
  ⟨level.block i v.lo.a v.lo.b, level.block (i + 1) v.lo.c v.lo.d,
   level.block (i + 2) v.hi.a v.hi.b, level.block (i + 3) v.hi.c v.hi.d⟩

@[inline] def select (v : Eight Node) : Nat → Node
  | 0 => v.lo.a
  | 1 => v.lo.b
  | 2 => v.lo.c
  | 3 => v.lo.d
  | 4 => v.hi.a
  | 5 => v.hi.b
  | 6 => v.hi.c
  | _ => v.hi.d

/-- Consume sixteen children at a time, retaining just the selected sibling
and the eight parents. The caller supplies a whole number of batches.
The parent address i is absolute within the tree, j is relative to this batch. -/
def reduceRow (input : LeafInput) (level : ParentLevel) :
    Nat → Nat → List (Four Node) → List (Four Node) × Option Node
  | i, j, a :: b :: c :: d :: rest =>
    let l := children input (2 * i) a b
    let r := children input (2 * i + 8) c d
    let p := hashEight ⟨parents level i l, parents level (i + 4) r⟩
    let here := if j < 8 then some (select l j)
      else if j < 16 then some (select r (j - 8)) else none
    let tail := reduceRow input level (i + 8) (j - 16) rest
    (p.lo :: p.hi :: tail.1, if j < 16 then here else tail.2)
  | _, _, _ => ([], none)

def opening (level : Nat → ParentLevel) (pick : Nat → Nat) (h : Nat)
    (low : Array Node) : Bytes × Bytes :=
  let levels := merkleNodes level h low
  (nodeAt levels h 0, ((List.range h).map fun k ↦ nodeAt levels k (pick k)).flatten)

/-- Stop at eight nodes, where the existing four-way and scalar tail applies. -/
def build (level : Nat → ParentLevel) (pick : Nat → Nat) :
    Nat → LeafInput → List (Four Node) → Bytes × Bytes
  | 0, input, groups => opening level pick 3 (row input 0 groups).toArray
  | n + 1, input, groups =>
    let (nextRow, sibling) := reduceRow input (level 1) 0 (pick 0) groups
    let (root, path) := build (fun k ↦ level (k + 1)) (fun k ↦ pick (k + 1)) n none nextRow
    (root, (sibling.map writeNode).getD [] ++ path)

/-- A full FORS tree has 256 groups of four secrets. Preserve the general
opening operation on shorter or longer inputs too. -/
def treeOpening (level : Nat → ParentLevel) (pick : Nat → Nat)
    (input : LeafInput) (groups : List (Four Node)) : Bytes × Bytes :=
  if groups.length = 2 ^ (A - 3 + 1) then build level pick (A - 3) input groups
  else opening level pick A (row input 0 groups).toArray

end leanSphincs.Fast.Fors
