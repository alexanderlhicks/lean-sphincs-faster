module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The first 36 bytes of the WOTS chain hash input. The last address word is supplied per step. -/
def chainPrefix (P : Bytes) (layer tree leaf chainIndex : Nat) : Bytes :=
  P ++ be 1 layer ++ be 8 tree ++ be 1 CHAIN ++ be 4 leaf ++ be 4 chainIndex

/-- The address ends in lane four. Read only the lanes its prefix occupies. -/
def chainTemplate (P : Bytes) (layer tree leaf chainIndex : Nat) : Packed :=
  let bytes := (chainPrefix P layer tree leaf chainIndex).toArray
  loadBlock fun offset ↦ if offset < bytes.size then readWord bytes offset else 0

def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  let h := toNat (Id.run (hashes.keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)))
  (List.range V).map fun i ↦ (h >>> (256 - 4 * (i + 1))) % 16

def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    (attempts counter : Nat) → Option (Nat × List Nat)
  | 0, _ => none
  | attempts + 1, counter =>
    let ds := digits P layer tree leaf M (be 4 counter)
    if ds.sum = T then some (counter, ds) else wotsCounter P layer tree leaf M attempts (counter + 1)

/-- Prepare the fixed portion of the address once and reuse it across the WOTS chain. -/
def chainNodes (P : Bytes) (layer tree leaf chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  let template := chainTemplate P layer tree leaf chainIndex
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

def wotsPkNode (P S : Bytes) (layer tree leaf : Nat) : Node :=
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let ends := starts.zipIdx.map fun (x, i) ↦ chain P layer tree leaf i x 0 (W - 1)
  hashNode (P ++ adrs layer tree WOTS_PK leaf ++ ends.flatten)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes := do
  let (counter, digits) ← wotsCounter P layer tree leaf M ATTEMPTS 0
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let values := starts.zipIdx.map fun (x, i) ↦ chain P layer tree leaf i x 0 (digits.getD i 0)
  some (be 4 counter ++ values.flatten)

end leanSphincs.Fast
