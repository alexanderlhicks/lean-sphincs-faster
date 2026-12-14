module

public import Fast.Hashes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The first 36 bytes of the WOTS chain hash input. The last address word is supplied per step. -/
def chainPrefix (P : Bytes) (layer tree leaf chainIndex : Nat) : Bytes :=
  P ++ be 1 layer ++ be 8 tree ++ be 1 CHAIN ++ be 4 leaf ++ be 4 chainIndex

def counterLane (step : Nat) : UInt64 :=
  ((step >>> 24).toUInt8.toUInt64 <<< 32) |||
  ((step >>> 16).toUInt8.toUInt64 <<< 40) |||
  ((step >>> 8).toUInt8.toUInt64 <<< 48) |||
  (step.toUInt8.toUInt64 <<< 56)

/-- A chain value between permutations, in little-endian lanes. -/
structure Node where
  lo : UInt64
  mid : UInt64
  hi : UInt16

def readNode (value : Bytes) : Node :=
  let bytes := value.toArray
  ⟨readWord bytes 0, readWord bytes 8, (readWord bytes 16).toUInt16⟩

def writeNode (node : Node) : Bytes :=
  wordBytes node.lo ++ wordBytes node.mid ++
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8]

/-- Keccak's initial block for an 18-byte WOTS value. The template occupies lanes 0–4.
The counter fills the rest of lane 4 and the padding starts after byte 57. -/
def chainBlock (template : Packed) (step : Nat) (node : Node) : Packed :=
  { template with
    a04 := template.a04 ||| counterLane step
    a05 := node.lo
    a06 := node.mid
    a07 := node.hi.toUInt64 ||| 0x10000
    a16 := 0x8000000000000000 }

def digestNode (state : Packed) : Node :=
  ⟨state.a00, state.a01, state.a02.toUInt16⟩

def chainStep (template : Packed) (node : Node) (step : Nat) : Node :=
  digestNode (permute (chainBlock template step node))

/-- Prepare the fixed portion of the address once and reuse it across the WOTS chain. -/
def chain (P : Bytes) (layer tree leaf chainIndex : Nat)
    (value : Bytes) (start stop : Nat) : Bytes :=
  if P.length = N ∧ value.length = N then
    match List.range' start (stop - start) with
    | [] => value
    | first :: rest =>
      let template := singleInit (chainPrefix P layer tree leaf chainIndex).toArray
      let node := chainStep template (readNode value) first
      writeNode (rest.foldl (chainStep template) node)
  else
    Gen.chain hashes P layer tree leaf chainIndex value start stop

end leanSphincs.Fast
