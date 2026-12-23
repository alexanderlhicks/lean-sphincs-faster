module

public import Fast.Fors
public import HashSigTools.Fast.Chain8
public import HashSigTools.Fast.Squeeze8

@[expose] public section

/-! Eight FORS trees at once, one tree per vector lane. Every hash of a tree level has the same
shape in all eight trees, so the eight inputs are built directly in the interleaved layout of the
eight-way permutation and the outputs stay interleaved as rows of `Nodes8`.

A lane's tree index sits in its template: bytes 38–41 hold `c * 2 ^ (A - z) + i` for tree `c`,
level `z` and position `i`, and since `i < 2 ^ (A - z)` this is the OR of the two parts. The
template carries the first part, the loop ORs in the second, the same for all lanes. -/

namespace leanSphincs.Fast.Fors8

open Spec FastKeccak FastKeccak.Chain8

/-- A lane template: the header with the lane's base index in bytes 38–41 and the final padding
bit, which every leaf and parent block sets. -/
def base (header : Packed) (b : Nat) : Packed :=
  { header with
    a04 := header.a04 ||| Chain20.stepHigh b
    a05 := Chain20.stepLow b
    a16 := 0x8000000000000000 }

def templates (header : Packed) (bases : Nat → Nat) : Eight.Wide :=
  Eight.interleave (Eight.ofFn fun k ↦ base header (bases k))

/-- Eight leaf inputs: the chain-step layout of `Chain20.chainBlock`. -/
@[inline] def leafWide (t : Eight.Wide) (i : Nat) (x : Nodes8) : Eight.Wide :=
  let h := Chain20.stepHigh i
  let l := Chain20.stepLow i
  { t with
    a04_0 := t.a04_0 ||| h
    a05_0 := t.a05_0 ||| l ||| (x.lo0 <<< 16)
    a06_0 := (x.lo0 >>> 48) ||| (x.mid0 <<< 16)
    a07_0 := (x.mid0 >>> 48) ||| ((x.hi0 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_1 := t.a04_1 ||| h
    a05_1 := t.a05_1 ||| l ||| (x.lo1 <<< 16)
    a06_1 := (x.lo1 >>> 48) ||| (x.mid1 <<< 16)
    a07_1 := (x.mid1 >>> 48) ||| ((x.hi1 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_2 := t.a04_2 ||| h
    a05_2 := t.a05_2 ||| l ||| (x.lo2 <<< 16)
    a06_2 := (x.lo2 >>> 48) ||| (x.mid2 <<< 16)
    a07_2 := (x.mid2 >>> 48) ||| ((x.hi2 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_3 := t.a04_3 ||| h
    a05_3 := t.a05_3 ||| l ||| (x.lo3 <<< 16)
    a06_3 := (x.lo3 >>> 48) ||| (x.mid3 <<< 16)
    a07_3 := (x.mid3 >>> 48) ||| ((x.hi3 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_4 := t.a04_4 ||| h
    a05_4 := t.a05_4 ||| l ||| (x.lo4 <<< 16)
    a06_4 := (x.lo4 >>> 48) ||| (x.mid4 <<< 16)
    a07_4 := (x.mid4 >>> 48) ||| ((x.hi4 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_5 := t.a04_5 ||| h
    a05_5 := t.a05_5 ||| l ||| (x.lo5 <<< 16)
    a06_5 := (x.lo5 >>> 48) ||| (x.mid5 <<< 16)
    a07_5 := (x.mid5 >>> 48) ||| ((x.hi5 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_6 := t.a04_6 ||| h
    a05_6 := t.a05_6 ||| l ||| (x.lo6 <<< 16)
    a06_6 := (x.lo6 >>> 48) ||| (x.mid6 <<< 16)
    a07_6 := (x.mid6 >>> 48) ||| ((x.hi6 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a04_7 := t.a04_7 ||| h
    a05_7 := t.a05_7 ||| l ||| (x.lo7 <<< 16)
    a06_7 := (x.lo7 >>> 48) ||| (x.mid7 <<< 16)
    a07_7 := (x.mid7 >>> 48) ||| ((x.hi7 &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000 }

/-- Eight parent inputs: the layout of `parentBlock`. -/
@[inline] def parentWide (t : Eight.Wide) (i : Nat) (x y : Nodes8) : Eight.Wide :=
  let h := Chain20.stepHigh i
  let l := Chain20.stepLow i
  { t with
    a04_0 := t.a04_0 ||| h
    a05_0 := t.a05_0 ||| l ||| (x.lo0 <<< 16)
    a06_0 := (x.lo0 >>> 48) ||| (x.mid0 <<< 16)
    a07_0 := (x.mid0 >>> 48) ||| ((x.hi0 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo0 <<< 48)
    a08_0 := (y.lo0 >>> 16) ||| (y.mid0 <<< 48)
    a09_0 := (y.mid0 >>> 16) ||| ((y.hi0 &&& 0xFFFFFFFF) <<< 48)
    a10_0 := ((y.hi0 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_1 := t.a04_1 ||| h
    a05_1 := t.a05_1 ||| l ||| (x.lo1 <<< 16)
    a06_1 := (x.lo1 >>> 48) ||| (x.mid1 <<< 16)
    a07_1 := (x.mid1 >>> 48) ||| ((x.hi1 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo1 <<< 48)
    a08_1 := (y.lo1 >>> 16) ||| (y.mid1 <<< 48)
    a09_1 := (y.mid1 >>> 16) ||| ((y.hi1 &&& 0xFFFFFFFF) <<< 48)
    a10_1 := ((y.hi1 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_2 := t.a04_2 ||| h
    a05_2 := t.a05_2 ||| l ||| (x.lo2 <<< 16)
    a06_2 := (x.lo2 >>> 48) ||| (x.mid2 <<< 16)
    a07_2 := (x.mid2 >>> 48) ||| ((x.hi2 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo2 <<< 48)
    a08_2 := (y.lo2 >>> 16) ||| (y.mid2 <<< 48)
    a09_2 := (y.mid2 >>> 16) ||| ((y.hi2 &&& 0xFFFFFFFF) <<< 48)
    a10_2 := ((y.hi2 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_3 := t.a04_3 ||| h
    a05_3 := t.a05_3 ||| l ||| (x.lo3 <<< 16)
    a06_3 := (x.lo3 >>> 48) ||| (x.mid3 <<< 16)
    a07_3 := (x.mid3 >>> 48) ||| ((x.hi3 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo3 <<< 48)
    a08_3 := (y.lo3 >>> 16) ||| (y.mid3 <<< 48)
    a09_3 := (y.mid3 >>> 16) ||| ((y.hi3 &&& 0xFFFFFFFF) <<< 48)
    a10_3 := ((y.hi3 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_4 := t.a04_4 ||| h
    a05_4 := t.a05_4 ||| l ||| (x.lo4 <<< 16)
    a06_4 := (x.lo4 >>> 48) ||| (x.mid4 <<< 16)
    a07_4 := (x.mid4 >>> 48) ||| ((x.hi4 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo4 <<< 48)
    a08_4 := (y.lo4 >>> 16) ||| (y.mid4 <<< 48)
    a09_4 := (y.mid4 >>> 16) ||| ((y.hi4 &&& 0xFFFFFFFF) <<< 48)
    a10_4 := ((y.hi4 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_5 := t.a04_5 ||| h
    a05_5 := t.a05_5 ||| l ||| (x.lo5 <<< 16)
    a06_5 := (x.lo5 >>> 48) ||| (x.mid5 <<< 16)
    a07_5 := (x.mid5 >>> 48) ||| ((x.hi5 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo5 <<< 48)
    a08_5 := (y.lo5 >>> 16) ||| (y.mid5 <<< 48)
    a09_5 := (y.mid5 >>> 16) ||| ((y.hi5 &&& 0xFFFFFFFF) <<< 48)
    a10_5 := ((y.hi5 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_6 := t.a04_6 ||| h
    a05_6 := t.a05_6 ||| l ||| (x.lo6 <<< 16)
    a06_6 := (x.lo6 >>> 48) ||| (x.mid6 <<< 16)
    a07_6 := (x.mid6 >>> 48) ||| ((x.hi6 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo6 <<< 48)
    a08_6 := (y.lo6 >>> 16) ||| (y.mid6 <<< 48)
    a09_6 := (y.mid6 >>> 16) ||| ((y.hi6 &&& 0xFFFFFFFF) <<< 48)
    a10_6 := ((y.hi6 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000
    a04_7 := t.a04_7 ||| h
    a05_7 := t.a05_7 ||| l ||| (x.lo7 <<< 16)
    a06_7 := (x.lo7 >>> 48) ||| (x.mid7 <<< 16)
    a07_7 := (x.mid7 >>> 48) ||| ((x.hi7 &&& 0xFFFFFFFF) <<< 16) ||| (y.lo7 <<< 48)
    a08_7 := (y.lo7 >>> 16) ||| (y.mid7 <<< 48)
    a09_7 := (y.mid7 >>> 16) ||| ((y.hi7 &&& 0xFFFFFFFF) <<< 48)
    a10_7 := ((y.hi7 &&& 0xFFFFFFFF) >>> 16) ||| 0x10000 }

def zero : Nodes8 := Nodes8.ofLanes fun _ ↦ ⟨0, 0, 0⟩

def leafRow (t : Eight.Wide) (secrets : Array Nodes8) : Array Nodes8 :=
  secrets.mapIdx fun i x ↦ lastNodes (Eight.permuteWide (leafWide t i x))

def parentRow (t : Eight.Wide) (low : Array Nodes8) : Array Nodes8 :=
  Array.ofFn (n := low.size / 2) fun i ↦
    lastNodes (Eight.permuteWide (parentWide t i (low.getD (2 * i) zero) (low.getD (2 * i + 1) zero)))

/-- The levels from leaves to root, as `merkleNodes` builds them for one tree. -/
def merkle (level : Nat → Eight.Wide) : Nat → Array Nodes8 → List (Array Nodes8)
  | 0, leaves => [leaves]
  | height + 1, leaves =>
    let levels := merkle level height leaves
    levels ++ [parentRow (level (height + 1)) (levels.getLastD #[])]

/-- The secrets of eight trees, as rows: `n` iterations of 17 groups, then one group, read from
eight interleaved SHAKE256 streams. -/
def secrets : Nat → Eight.Wide → List Nodes8
  | 0, w => Squeeze8.rows4 w []
  | n + 1, w =>
    let b1 := Eight.permuteWide w
    let b2 := Eight.permuteWide b1
    let b3 := Eight.permuteWide b2
    let b4 := Eight.permuteWide b3
    let b5 := Eight.permuteWide b4
    let b6 := Eight.permuteWide b5
    let b7 := Eight.permuteWide b6
    let b8 := Eight.permuteWide b7
    let b9 := Eight.permuteWide b8
    Squeeze8.rows17 w b1 b2 b3 b4 b5 b6 b7 b8 b9 (secrets n (Eight.permuteWide b9))

def nodeAt (levels : List (Array Nodes8)) (k z i : Nat) : Bytes :=
  (((levels.getD z #[])[i]?).map fun x ↦ writeNode (x.get k)).getD []

/-- Eight full trees from their entries and first SHAKE256 states: the root and the signature
part of each opening. -/
def openings (header : Packed) (es : Eight Fors.Entry) (states : Eight Packed) :
    Eight (Bytes × Bytes) :=
  let low := (secrets 15 (Eight.interleave states)).toArray
  let level := fun z ↦ templates (withHeight header z) fun k ↦ (es.get k).2 * 2 ^ (A - z)
  let levels := merkle level A (leafRow (level 0) low)
  Eight.ofFn fun k ↦
    let s := (es.get k).1
    (nodeAt levels k A 0, nodeAt [low] k 0 s ++
      ((List.range A).map fun z ↦ nodeAt levels k z ((s / 2 ^ z).xor 1)).flatten)

/-- The lowest `A - 3` levels of one tree as eight subtrees, one per lane. Lane `k` holds the
subtree over the `k`-th eighth of the leaves, and row `j` of a level holds node `j` of each
subtree. A subtree's addresses are those of its part of the full tree: `c * 2 ^ (A - z) +
k * 2 ^ (A - 3 - z) + j`, which the template splits as `(8 * c + k) * 2 ^ (A - 3 - z)` OR `j`. -/
def subtrees (header : Packed) (c : Nat) (secrets : Array Node) : List (Array Nodes8) :=
  let m := A - 3
  let low := Array.ofFn (n := 2 ^ m) fun j ↦
    Nodes8.ofLanes fun k ↦ secrets.getD (k * 2 ^ m + j) ⟨0, 0, 0⟩
  let level := fun z ↦ templates (withHeight header z) fun k ↦ (8 * c + k) * 2 ^ (m - z)
  merkle level m (leafRow (level 0) low)

/-- One full tree from its `2 ^ A` secrets: the eight subtrees in lanes, then the three levels
above their roots hashed alone. Node `j` of level `z < A - 3` is node `j % 2 ^ (A - 3 - z)` of
subtree `j / 2 ^ (A - 3 - z)`. -/
def single (header : Packed) (s c : Nat) (secrets : Array Node) : Bytes × Bytes :=
  let m := A - 3
  let levels := subtrees header c secrets
  let roots := (levels.getD m #[]).getD 0 zero
  let top := merkleNodes (fun z ↦ ⟨withHeight header (z + m), c * 2 ^ (A - (z + m))⟩) 3
    (Array.ofFn (n := 8) fun k ↦ roots.get k)
  let low := (List.range m).map fun z ↦
    let j := (s / 2 ^ z).xor 1
    nodeAt levels (j / 2 ^ (m - z)) z (j % 2 ^ (m - z))
  let high := (List.range 3).map fun z ↦ Fast.nodeAt top z ((s / 2 ^ (z + m)).xor 1)
  (Fast.nodeAt top 3 0, writeNode (secrets.getD s ⟨0, 0, 0⟩) ++ (low ++ high).flatten)

end leanSphincs.Fast.Fors8
