module

public import Fast.Tree
public import Fast.Counter

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The first four lanes are common to every chain of the same one-time key. -/
def chainHead (P : Bytes) (layer tree leaf : Nat) : Bytes :=
  treePrefix P layer tree CHAIN leaf

def chainHeader (P : Bytes) (layer tree leaf : Nat) : Packed :=
  singleInit (chainHead P layer tree leaf).toArray

def chainPrefix (P : Bytes) (layer tree leaf chainIndex : Nat) : Bytes :=
  chainHead P layer tree leaf ++ be 4 chainIndex

/-- The chain index and step occupy the same address words as tree height and index. -/
def chainNodesWith (header : Packed) (chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  steps.foldl (chainStep (withHeight header chainIndex)) node

def chainNodes (P : Bytes) (layer tree leaf chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  chainNodesWith (chainHeader P layer tree leaf) chainIndex node steps

/-- The byte-level chain, including the reference behavior for unusual input lengths. -/
def chainWith (header : Packed) (P : Bytes) (layer tree leaf chainIndex : Nat)
    (value : Bytes) (start stop : Nat) : Bytes :=
  if P.length = N ∧ value.length = N then
    match List.range' start (stop - start) with
    | [] => value
    | first :: rest => writeNode (chainNodesWith header chainIndex (readNode value) (first :: rest))
  else
    Gen.chain hashes P layer tree leaf chainIndex value start stop

def chain (P : Bytes) (layer tree leaf chainIndex : Nat) (value : Bytes) (start stop : Nat) : Bytes :=
  chainWith (chainHeader P layer tree leaf) P layer tree leaf chainIndex value start stop

def wotsPkNode (P S : Bytes) (layer tree leaf : Nat) : Node :=
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let header := chainHeader P layer tree leaf
  let ends := starts.zipIdx.map fun (x, i) ↦ chainWith header P layer tree leaf i x 0 (W - 1)
  hashNode (P ++ adrs layer tree WOTS_PK leaf ++ ends.flatten)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes := do
  let (counter, digits) ← wotsCounter P layer tree leaf M ATTEMPTS 0
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let header := chainHeader P layer tree leaf
  let values := starts.zipIdx.map fun (x, i) ↦ chainWith header P layer tree leaf i x 0 (digits.getD i 0)
  some (be 4 counter ++ values.flatten)

end leanSphincs.Fast
