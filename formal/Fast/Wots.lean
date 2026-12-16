module

public import HashSigTools.Fast.Chains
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

/-- Run the common suffix of four chains on their original address templates. -/
def chainSteps4 (templates : Four Packed) (nodes : Four Node) (steps : List Nat) : Four Node :=
  steps.foldl (fun values step ↦
    let blocks := templates.zipWith (fun header value ↦ chainBlock header step value) values
    (permute4 blocks).map digestNode) nodes

/-- Group the starting digits by their two high bits. Keep the chain address
from the signature even when its evaluation is moved to another batch. -/
def recoverNodes (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  let digits := ds.toArray
  let chains := values.zipIdx.map fun (v, i) ↦
    FastKeccak.Chain.mk i (digits[i]?.getD 0) v
  FastKeccak.Chain.recover (withHeight header) chainStep chainSteps4 (W - 1) (if ds.isEmpty then 0 else 2) 2 chains

/-- Consume fixed-width nodes directly from one SHAKE or signature byte string. -/
def readNodes : Nat → Bytes → List Node
  | 0, _ => []
  | n + 1, data => readChainValue data :: readNodes n (data.drop N)

/-- Serialize the endpoints once, in the order required by WOTS compression. -/
def writeNodes : List Node → Bytes
  | [] => []
  | v :: vs => prependWord v.lo (prependWord v.mid
      (v.hi.toUInt8 :: (v.hi >>> 8).toUInt8 :: writeNodes vs))

def endpointBytes (P : Bytes) (layer tree leaf : Nat) (data : Bytes) (ds : List Nat) : Bytes :=
  let header := chainHeader P layer tree leaf
  if P.length = N ∧ data.length = V * N then
    writeNodes (recoverNodes header ds (readNodes V data))
  else
    ((chunks data N).zipIdx.map fun (v, i) ↦
      chainWith header P layer tree leaf i v (ds.getD i 0) (W - 1)).flatten

def wotsPkNode (P S : Bytes) (layer tree leaf : Nat) : Node :=
  let material := Id.run (hashes.shake256 (P ++ adrs layer tree WOTS_PRF leaf ++ S) (V * N))
  hashNode (P ++ adrs layer tree WOTS_PK leaf ++ endpointBytes P layer tree leaf material [])

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes := do
  let (counter, digits) ← wotsCounter P layer tree leaf M ATTEMPTS 0
  let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
  let header := chainHeader P layer tree leaf
  let values := starts.zipIdx.map fun (x, i) ↦ chainWith header P layer tree leaf i x 0 (digits.getD i 0)
  some (be 4 counter ++ values.flatten)

end leanSphincs.Fast
