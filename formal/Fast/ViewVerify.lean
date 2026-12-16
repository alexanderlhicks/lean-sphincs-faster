module

public import Fast.Driver
public import Fast.Signature
public import Fast.Tree
public import Fast.Wots

@[expose] public section

namespace leanSphincs.Fast.ViewVerify

open Spec FastKeccak

def wotsRoot (P : Bytes) (layer tree leaf : Nat) (message : Node) (sig : Span) : Option Node := do
  let digits := Fast.digits P layer tree leaf (writeNode message) (sig.take 4).toBytes
  if digits.sum ≠ T then none else
    let header := chainHeader P layer tree leaf
    let nodes := ((sig.drop 4).chunks N).map Span.node
    let ends := writeNodes (recoverNodes header digits nodes)
    some (hashNode (P ++ adrs layer tree WOTS_PK leaf ++ ends))

def climb (header : Packed) (nodeIndex : Nat → Nat → Nat) (leaf : Nat) (node : Node) (path : List Span) : Node :=
  path.zipIdx.foldl (fun node (sibling, z) ↦
    let index := nodeIndex (z + 1) (leaf / 2 ^ (z + 1))
    if leaf / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node sibling.node
    else parentHash header (z + 1) index sibling.node node) node

abbrev Opening := (Nat × Span) × Nat

def forsLeafBlock (header : Packed) (x : Opening) : Packed :=
  chainBlock (withHeight header 0) (forsIndex x.2 0 x.1.1) (x.1.2.take N).node

def forsParentBlock (header : Packed) (x : Opening) (node : Node) (entry : Span × Nat) : Packed :=
  let (sibling, z) := entry
  let s := x.1.1
  let index := forsIndex x.2 (z + 1) (s / 2 ^ (z + 1))
  let t := withHeight header (z + 1)
  if s / 2 ^ z % 2 = 0 then parentBlock t index node sibling.node
  else parentBlock t index sibling.node node

def forsClimb (header : Packed) (x : Opening) (node : Node) (path : List (Span × Nat)) : Node :=
  path.foldl (fun v entry ↦ digestNode (permute (forsParentBlock header x v entry))) node

/-- All valid FORS openings have the same height. On uneven paths, finish the
remaining steps independently, including any final partial path. -/
def forsClimb4 (header : Packed) (xs : Four Opening) (nodes : Four Node) :
    List (Span × Nat) → List (Span × Nat) → List (Span × Nat) → List (Span × Nat) → Four Node
  | a :: as, b :: bs, c :: cs, d :: ds =>
    let blocks : Four Packed := ⟨forsParentBlock header xs.a nodes.a a, forsParentBlock header xs.b nodes.b b,
      forsParentBlock header xs.c nodes.c c, forsParentBlock header xs.d nodes.d d⟩
    forsClimb4 header xs ((permute4 blocks).map digestNode) as bs cs ds
  | as, bs, cs, ds =>
    ⟨forsClimb header xs.a nodes.a as, forsClimb header xs.b nodes.b bs,
     forsClimb header xs.c nodes.c cs, forsClimb header xs.d nodes.d ds⟩

def openingRoot (header : Packed) (x : Opening) : Node :=
  forsClimb header x (digestNode (permute (forsLeafBlock header x))) ((x.1.2.drop N).chunks N).zipIdx

def openingRoots4 (header : Packed) (xs : Four Opening) : Four Node :=
  let leaves := (permute4 (xs.map (forsLeafBlock header))).map digestNode
  let paths := xs.map fun x ↦ ((x.1.2.drop N).chunks N).zipIdx
  forsClimb4 header xs leaves paths.a paths.b paths.c paths.d

def forsRoot (P : Bytes) (tree keypair : Nat) (indices : List Nat) (sig : Span) : Node :=
  let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
  let openings := (indices.zip (sig.chunks ((A + 1) * N))).zipIdx
  let roots := mapInFours (openingRoot header) (openingRoots4 header) openings
  hashNode (P ++ adrs 0 tree FORS_ROOTS keypair ++ writeNodes roots)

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
