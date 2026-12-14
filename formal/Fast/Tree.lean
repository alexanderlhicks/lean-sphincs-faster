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

@[inline] def climbStep (header : Packed) (nodeIndex : Nat → Nat → Nat) (leaf : Nat)
    (node : Node) (entry : Bytes × Nat) : Node :=
  let (sibling, z) := entry
  let sibling := readNode sibling
  let index := nodeIndex (z + 1) (leaf / 2 ^ (z + 1))
  if leaf / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node sibling
  else parentHash header (z + 1) index sibling node

def treeClimb (P : Bytes) (layer tree leaf : Nat) (value : Bytes) (path : List Bytes) : Bytes :=
  if P.length = N ∧ value.length = N ∧ path.all (fun sibling ↦ sibling.length == N) then
    match path.zipIdx with
    | [] => value
    | first :: rest =>
      let header := singleInit (treePrefix P layer tree TREE 0).toArray
      let step := climbStep header (fun _ index ↦ index) leaf
      writeNode (rest.foldl step (step (readNode value) first))
  else
    Gen.climb (Gen.treeNode hashes P layer tree) value leaf path

def forsIndex (treeNumber height index : Nat) : Nat := treeNumber * 2 ^ (A - height) + index

def forsOpeningRoot (P : Bytes) (tree keypair treeNumber leaf : Nat) (opening : Bytes) : Bytes :=
  let secret := opening.take N
  let path := chunks (opening.drop N) N
  if P.length = N ∧ secret.length = N ∧ path.all (fun sibling ↦ sibling.length == N) then
    let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
    let leafHash := chainStep (withHeight header 0) (readNode secret) (forsIndex treeNumber 0 leaf)
    writeNode (path.zipIdx.foldl (climbStep header (forsIndex treeNumber) leaf) leafHash)
  else
    Gen.forsOpeningRoot hashes P tree keypair treeNumber leaf opening

end leanSphincs.Fast
