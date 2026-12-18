module

public import HashSigTools.Fast.Chains
public import HashSigTools.Fast.Chain8
public import Fast.Recover
public import Fast.Counter
public import Fast.Compression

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

/-- A chain value has two full lanes followed by four bytes. -/
def readChainValue (value : Bytes) : Node :=
  let (lo, rest) := popWord value
  let (mid, tail) := popWord rest
  ⟨lo, mid, (tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8) |||
    ((tail.getD 2 0).toUInt64 <<< 16) ||| ((tail.getD 3 0).toUInt64 <<< 24)⟩

def writeChainValue (node : Node) : Bytes :=
  prependWord node.lo (prependWord node.mid
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8, (node.hi >>> 16).toUInt8, (node.hi >>> 24).toUInt8])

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

/-- Group the starting digits by their two high bits. Keep the chain address
from the signature even when its evaluation is moved to another batch. -/
def recoverFour (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  let digits := ds.toArray
  let chains := values.zipIdx.map fun (v, i) ↦
    FastKeccak.Chain.mk i (digits[i]?.getD 0) v
  FastKeccak.Chain.recover (withHeight header) chainStep Chain20.run (W - 1) (if ds.isEmpty then 0 else 2) 2 chains

def recoverNodes (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  if Chain8.eightChains then
    let digits := ds.toArray
    Recover.run header (fun i ↦ digits[i]?.getD 0) (W - 1) values
  else recoverFour header ds values

def wotsPkNode (P S : Bytes) (layer tree leaf : Nat) : Node :=
  let input := P ++ adrs layer tree WOTS_PRF leaf ++ S
  let header := chainHeader P layer tree leaf
  let addr := adrs layer tree WOTS_PK leaf
  if P.length = N then
    let ends := Chain8.endpoints (withHeight header) (W - 1) (V / 4) input
    compress P addr ends
  else
    let material := Id.run (hashes.shake256 input (V * N))
    let ends := (chunks material N).zipIdx.map fun (v, i) ↦
      chainWith header P layer tree leaf i v 0 (W - 1)
    hashNode (P ++ addr ++ ends.flatten)

/-- Unpack four secret nodes from each nine SHAKE lanes. Only the
endpoints are serialized. Keep the general path for unusual public seeds. -/
def wotsValues (P S : Bytes) (layer tree leaf : Nat) (digits : List Nat) : Bytes :=
  let header := chainHeader P layer tree leaf
  if P.length = N then
    let ws := ShakeChains.lanes (P ++ adrs layer tree WOTS_PRF leaf ++ S) (V / 4)
    let starts := ShakeChains.consume (fun _ ↦ id) 0 (V / 4) ws
    let ds := digits.toArray
    let values := SignChains.run header (fun i ↦ ds[i]?.getD 0) starts
    values.flatMap writeChainValue
  else
    let starts := Id.run (Gen.wotsSecrets hashes P S layer tree leaf)
    starts.zipIdx.flatMap fun (x, i) ↦ chainWith header P layer tree leaf i x 0 (digits.getD i 0)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes := do
  let (counter, digits) ← wotsCounter P layer tree leaf M ATTEMPTS 0
  some (be 4 counter ++ wotsValues P S layer tree leaf digits)

end leanSphincs.Fast
