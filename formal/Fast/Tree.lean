module

public import Fast.Nodes
public import HashSigTools.Fast.Chain8

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The public seed and the address through its key-pair word: 34 bytes, the last two in lane 4. -/
def treePrefix (P : Bytes) (layer tree kind keypair : Nat) : Bytes :=
  P ++ be 1 layer ++ be 8 tree ++ be 1 kind ++ be 4 keypair

/-- The height's four big-endian bytes are input bytes 34–37, bits 16–47 of lane 4. -/
@[inline] def heightBits (height : Nat) : UInt64 :=
  let w := height.toUInt32
  ((w >>> 24).toUInt8.toUInt64 <<< 16) ||| ((w >>> 16).toUInt8.toUInt64 <<< 24) |||
    ((w >>> 8).toUInt8.toUInt64 <<< 32) ||| (w.toUInt8.toUInt64 <<< 40)

def withHeight (header : Packed) (height : Nat) : Packed :=
  { header with a04 := header.a04 ||| heightBits height }

/-- The 82-byte parent input followed by Keccak padding. The index fills bytes 38–41 as a chain
step does, the left child bytes 42–61 and the right child bytes 62–81. -/
def parentBlock (template : Packed) (index : Nat) (left right : Node) : Packed :=
  let lh := left.hi &&& 0xFFFFFFFF
  let rh := right.hi &&& 0xFFFFFFFF
  { template with
    a04 := template.a04 ||| Chain20.stepHigh index
    a05 := Chain20.stepLow index ||| (left.lo <<< 16)
    a06 := (left.lo >>> 48) ||| (left.mid <<< 16)
    a07 := (left.mid >>> 48) ||| (lh <<< 16) ||| (right.lo <<< 48)
    a08 := (right.lo >>> 16) ||| (right.mid <<< 48)
    a09 := (right.mid >>> 16) ||| (rh <<< 48)
    a10 := (rh >>> 16) ||| 0x10000
    a16 := 0x8000000000000000 }

def parentHash (header : Packed) (height index : Nat) (left right : Node) : Node :=
  digestNode (permute (parentBlock (withHeight header height) index left right))

def forsIndex (treeNumber height index : Nat) : Nat := treeNumber * 2 ^ (A - height) + index

/-- Use one eight-way permutation on AVX-512, two four-way ones elsewhere. -/
def hashEight (xs : Eight Packed) : Eight Node :=
  if Chain8.eightChains then (Eight.permute8 xs).map digestNode
  else ⟨(permute4 xs.lo).map digestNode, (permute4 xs.hi).map digestNode⟩

/-- Hash a level in index order without allocating a list of indices.
The final four parents share a permutation. A shorter tail is scalar. -/
@[specialize] def parentRange (input : Nat → Packed) : Nat → Nat → List Node
  | start, n + 8 =>
    let ys := hashEight
      ⟨⟨input start, input (start + 1), input (start + 2), input (start + 3)⟩,
       ⟨input (start + 4), input (start + 5), input (start + 6), input (start + 7)⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (parentRange input (start + 8) n))
  | start, n =>
    mapInFours (fun i ↦ digestNode (permute (input i)))
      (fun is ↦ (permute4 (is.map input)).map digestNode) (List.range' start n)

/-- Compute the address prefix and global index offset once per level. -/
structure ParentLevel where
  header : Packed
  base : Nat

def ParentLevel.block (level : ParentLevel) (i : Nat) (left right : Node) : Packed :=
  parentBlock level.header (level.base + i) left right

def parentLevel (level : ParentLevel) (low : Array Node) : List Node :=
  let input := fun i ↦ level.block i (low.getD (2 * i) ⟨0, 0, 0⟩) (low.getD (2 * i + 1) ⟨0, 0, 0⟩)
  parentRange input 0 (low.size / 2)

/-- The levels from leaves to root. Each level gives constant-time access to its packed nodes. -/
def merkleNodes (level : Nat → ParentLevel) :
    Nat → Array Node → List (Array Node)
  | 0, leaves => [leaves]
  | height + 1, leaves =>
    let levels := merkleNodes level height leaves
    let high := parentLevel (level (height + 1)) (levels.getLastD #[])
    levels ++ [high.toArray]

def nodeAt (levels : List (Array Node)) (z i : Nat) : Bytes :=
  (((levels.getD z #[])[i]?).map writeNode).getD []

def treeParentLevel (P : Bytes) (layer tree : Nat) : Nat → ParentLevel :=
  let header := singleInit (treePrefix P layer tree TREE 0).toArray
  fun z ↦ ⟨withHeight header z, 0⟩

def forsLeafWith (header : Packed) (P : Bytes) (tree keypair c s : Nat) (value : Bytes) : Node :=
  if P.length = N ∧ value.length = N then
    chainStep (withHeight header 0) (readNode value) (forsIndex c 0 s)
  else
    hashNode (P ++ adrs 0 tree FORS_TREE keypair 0 (forsIndex c 0 s) ++ value)

def forsLeaf (P : Bytes) (tree keypair c s : Nat) (value : Bytes) : Node :=
  let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
  forsLeafWith header P tree keypair c s value

end leanSphincs.Fast
