module

public import Fast.Driver
public import Fast.Signature
public import Fast.Tree
public import Fast.Wots

@[expose] public section

namespace leanSphincs.Fast.ViewVerify

open Spec FastKeccak

def hashNode (data : Bytes) : Node :=
  let digest := keccak256Short data
  ⟨digest[0], digest[1], digest[2].toUInt16⟩

def wotsRoot (P : Bytes) (layer tree leaf : Nat) (message : Node) (sig : Span) : Option Node := do
  let digits := Gen.digits hashes P layer tree leaf (writeNode message) (sig.take 4).toBytes
  if digits.sum ≠ T then none else
    let ends := ((sig.drop 4).chunks N).zipIdx.map fun (value, i) ↦
      let start := digits.getD i 0
      writeNode (chainNodes P layer tree leaf i value.node (List.range' start (W - 1 - start)))
    some (hashNode (P ++ adrs layer tree WOTS_PK leaf ++ ends.flatten))

def climb (header : Packed) (nodeIndex : Nat → Nat → Nat) (leaf : Nat) (node : Node) (path : List Span) : Node :=
  path.zipIdx.foldl (fun node (sibling, z) ↦
    let index := nodeIndex (z + 1) (leaf / 2 ^ (z + 1))
    if leaf / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node sibling.node
    else parentHash header (z + 1) index sibling.node node) node

def forsRoot (P : Bytes) (tree keypair : Nat) (indices : List Nat) (sig : Span) : Node :=
  let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
  let roots := (indices.zip (sig.chunks ((A + 1) * N))).zipIdx.map fun ((s, opening), c) ↦
    let leaf := chainStep (withHeight header 0) (opening.take N).node (forsIndex c 0 s)
    writeNode (climb header (forsIndex c) s leaf ((opening.drop N).chunks N))
  hashNode (P ++ adrs 0 tree FORS_ROOTS keypair ++ roots.flatten)

def layerRoot (P : Bytes) (index layer : Nat) (message : Node) (sig : Span) : Option Node := do
  let (tree, leaf) := position index layer
  let pk ← wotsRoot P layer tree leaf message (sig.take (4 + V * N))
  let header := singleInit (treePrefix P layer tree TREE 0).toArray
  some (climb header (fun _ index ↦ index) leaf pk ((sig.drop (4 + V * N)).chunks N))

def rootMatches (node : Node) (expected : Bytes) : Bool :=
  let root := (Span.ofBytes expected).node
  node.lo == root.lo && node.mid == root.mid && node.hi == root.hi

def verify : Bytes → Bytes → Span → Bool :=
  Driver.verifyWith hashes Span.size Span.take Span.drop Span.toBytes rootMatches layerRoot forsRoot

end leanSphincs.Fast.ViewVerify
