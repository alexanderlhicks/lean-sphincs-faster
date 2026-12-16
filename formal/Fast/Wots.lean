module

public import HashSigTools.Fast.Four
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

/-- A chain value has two full lanes followed by two bytes. -/
def readChainValue (value : Bytes) : Node :=
  let (lo, rest) := popWord value
  let (mid, tail) := popWord rest
  ⟨lo, mid, ((tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8)).toUInt16⟩

def writeChainValue (node : Node) : Bytes :=
  prependWord node.lo (prependWord node.mid [node.hi.toUInt8, (node.hi >>> 8).toUInt8])

/-- The byte-level chain, including the reference behavior for unusual input lengths. -/
def chainWith (header : Packed) (P : Bytes) (layer tree leaf chainIndex : Nat)
    (value : Bytes) (start stop : Nat) : Bytes :=
  if P.length = N ∧ value.length = N then
    match List.range' start (stop - start) with
    | [] => value
    | first :: rest => writeChainValue (chainNodesWith header chainIndex (readChainValue value) (first :: rest))
  else
    Gen.chain hashes P layer tree leaf chainIndex value start stop

def chain (P : Bytes) (layer tree leaf chainIndex : Nat) (value : Bytes) (start stop : Nat) : Bytes :=
  chainWith (chainHeader P layer tree leaf) P layer tree leaf chainIndex value start stop

/-- All four public-key chains start at step zero and run to the same endpoint. -/
def chainSteps4 (templates : Four Packed) (nodes : Four Node) (steps : List Nat) : Four Node :=
  steps.foldl (fun values step ↦
    let blocks := templates.zipWith (fun header value ↦ chainBlock header step value) values
    (permute4 blocks).map digestNode) nodes

def pkChain (header : Packed) (P : Bytes) (layer tree leaf : Nat) (x : Bytes × Nat) : Bytes :=
  chainWith header P layer tree leaf x.2 x.1 0 (W - 1)

def pkChains4 (header : Packed) (P : Bytes) (layer tree leaf : Nat)
    (xs : Four (Bytes × Nat)) : Four Bytes :=
  if P.length = N ∧ xs.a.1.length = N ∧ xs.b.1.length = N ∧
      xs.c.1.length = N ∧ xs.d.1.length = N then
    let templates := xs.map fun x ↦ withHeight header x.2
    let nodes := xs.map fun x ↦ readChainValue x.1
    (chainSteps4 templates nodes (List.range' 0 (W - 1))).map writeChainValue
  else xs.map (pkChain header P layer tree leaf)

def wotsPkNode (P S : Bytes) (layer tree leaf : Nat) : Node :=
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let header := chainHeader P layer tree leaf
  let ends := mapInFours (pkChain header P layer tree leaf) (pkChains4 header P layer tree leaf) starts.zipIdx
  hashNode (P ++ adrs layer tree WOTS_PK leaf ++ ends.flatten)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes := do
  let (counter, digits) ← wotsCounter P layer tree leaf M ATTEMPTS 0
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let header := chainHeader P layer tree leaf
  let values := starts.zipIdx.map fun (x, i) ↦ chainWith header P layer tree leaf i x 0 (digits.getD i 0)
  some (be 4 counter ++ values.flatten)

end leanSphincs.Fast
