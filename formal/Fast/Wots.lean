module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The first 36 bytes of the WOTS chain hash input. The last address word is supplied per step. -/
def chainPrefix (P : Bytes) (layer tree leaf chainIndex : Nat) : Bytes :=
  P ++ be 1 layer ++ be 8 tree ++ be 1 CHAIN ++ be 4 leaf ++ be 4 chainIndex

/-- Prepare the fixed portion of the address once and reuse it across the WOTS chain. -/
def chainNodes (P : Bytes) (layer tree leaf chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  let template := singleInit (chainPrefix P layer tree leaf chainIndex).toArray
  steps.foldl (chainStep template) node

/-- The byte-level chain, including the reference behavior for unusual input lengths. -/
def chain (P : Bytes) (layer tree leaf chainIndex : Nat)
    (value : Bytes) (start stop : Nat) : Bytes :=
  if P.length = N ∧ value.length = N then
    match List.range' start (stop - start) with
    | [] => value
    | first :: rest => writeNode (chainNodes P layer tree leaf chainIndex (readNode value) (first :: rest))
  else
    Gen.chain hashes P layer tree leaf chainIndex value start stop

end leanSphincs.Fast
