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

end leanSphincs.Fast
