module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The first 36 bytes of the WOTS chain hash input. The last address word is supplied per step. -/
def chainPrefix (P : Bytes) (layer tree leaf chainIndex : Nat) : Bytes :=
  P ++ be 1 layer ++ be 8 tree ++ be 1 CHAIN ++ be 4 leaf ++ be 4 chainIndex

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
