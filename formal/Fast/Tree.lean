module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The public seed and the address through its key-pair word, occupying four lanes. -/
def treePrefix (P : Bytes) (layer tree kind keypair : Nat) : Bytes :=
  P ++ be 1 layer ++ be 8 tree ++ be 1 kind ++ be 4 keypair

def heightLane (height : Nat) : UInt64 :=
  (height >>> 24).toUInt8.toUInt64 |||
  ((height >>> 16).toUInt8.toUInt64 <<< 8) |||
  ((height >>> 8).toUInt8.toUInt64 <<< 16) |||
  (height.toUInt8.toUInt64 <<< 24)

def withHeight (header : Packed) (height : Nat) : Packed :=
  { header with a04 := heightLane height }

/-- The 76-byte parent input followed by Keccak padding. The right child's lanes start
18 bytes after the left child's lanes, so their boundary falls inside lane 7. -/
def parentBlock (template : Packed) (index : Nat) (left right : Node) : Packed :=
  { template with
    a04 := template.a04 ||| counterLane index
    a05 := left.lo
    a06 := left.mid
    a07 := left.hi.toUInt64 ||| (right.lo <<< 16)
    a08 := (right.lo >>> 48) ||| (right.mid <<< 16)
    a09 := (right.mid >>> 48) ||| (right.hi.toUInt64 <<< 16) ||| 0x100000000
    a16 := 0x8000000000000000 }

def parentHash (header : Packed) (height index : Nat) (left right : Node) : Node :=
  digestNode (permute (parentBlock (withHeight header height) index left right))

def forsIndex (treeNumber height index : Nat) : Nat := treeNumber * 2 ^ (A - height) + index

/-- Hash adjacent pairs, batching four independent parents at the same height.
The last two levels of a binary tree use the scalar tail. -/
def parentLevel (block : Nat → Node → Node → Packed) (low : Array Node) : List Node :=
  let input := fun i ↦ block i (low.getD (2 * i) ⟨0, 0, 0⟩) (low.getD (2 * i + 1) ⟨0, 0, 0⟩)
  mapInFours (fun i ↦ digestNode (permute (input i)))
    (fun is ↦ (permute4 (is.map input)).map digestNode) (List.range (low.size / 2))

/-- The levels from leaves to root. Each level gives constant-time access to its packed nodes. -/
def merkleNodes (block : Nat → Nat → Node → Node → Packed) :
    Nat → Array Node → List (Array Node)
  | 0, leaves => [leaves]
  | height + 1, leaves =>
    let levels := merkleNodes block height leaves
    let high := parentLevel (block (height + 1)) (levels.getLastD #[])
    levels ++ [high.toArray]

def nodeAt (levels : List (Array Node)) (z i : Nat) : Bytes :=
  (((levels.getD z #[])[i]?).map writeNode).getD []

def treeParentBlock (P : Bytes) (layer tree : Nat) : Nat → Nat → Node → Node → Packed :=
  let header := singleInit (treePrefix P layer tree TREE 0).toArray
  fun z ↦ parentBlock (withHeight header z)

def forsLeafWith (header : Packed) (P : Bytes) (tree keypair c s : Nat) (value : Bytes) : Node :=
  if P.length = N ∧ value.length = N then
    chainStep (withHeight header 0) (readNode value) (forsIndex c 0 s)
  else
    hashNode (P ++ adrs 0 tree FORS_TREE keypair 0 (forsIndex c 0 s) ++ value)

def forsLeaf (P : Bytes) (tree keypair c s : Nat) (value : Bytes) : Node :=
  let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
  forsLeafWith header P tree keypair c s value

end leanSphincs.Fast
