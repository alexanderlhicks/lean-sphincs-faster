module

public import Fast.Driver
public import Fast.Digest
public import Fast.Signature
public import Fast.Tree
public import Fast.VerifyCompression
public import Fast.VerifyHeader
public import Fast.Wots

@[expose] public section

namespace leanSphincs.Fast.ViewVerify

open Spec FastKeccak

/-- Decode the next WOTS node directly instead of retaining a list of spans. -/
def readNodes (sig : Span) : List Node :=
  if sig.size = 0 then []
  else (sig.take N).node :: readNodes (sig.drop N)
termination_by sig.size
decreasing_by simp only [Span.drop, N]; omega

/-- The encoding hash input is the 42-byte header, the 20-byte message node and the
four counter bytes in signature order (bytes 62–65), then the first padding byte. -/
def encodingBlock (header : Packed) (value : Node) (a b c d : UInt8) : Packed :=
  { header with
    a05 := value.lo <<< 16
    a06 := (value.lo >>> 48) ||| (value.mid <<< 16)
    a07 := (value.mid >>> 48) ||| ((value.hi &&& 0xFFFFFFFF) <<< 16) ||| (a.toUInt64 <<< 48) |||
      (b.toUInt64 <<< 56)
    a08 := c.toUInt64 ||| (d.toUInt64 <<< 8) ||| 0x10000
    a16 := 0x8000000000000000 }

def wotsDigits (P : Bytes) (layer tree leaf : Nat) (message : Node) (counter : Bytes) : List Nat :=
  match counter with
  | [a, b, c, d] =>
    if P.length = N then
      let header := verifyHeader P layer tree ENCODING leaf
      digestDigits (packedDigest (permute (encodingBlock header message a b c d)))
    else digits P layer tree leaf (writeNode message) counter
  | _ => digits P layer tree leaf (writeNode message) counter

def wotsRoot (P : Bytes) (layer tree leaf : Nat) (message : Node) (sig : Span) : Option Node := do
  let digits := wotsDigits P layer tree leaf message (sig.take 4).toBytes
  if digits.sum ≠ T then none else
    let header := verifyHeader P layer tree CHAIN leaf
    let nodes := readNodes (sig.drop 4)
    some (VerifyCompression.wotsAt P layer tree leaf (recoverNodes header digits nodes))

def climb (header : Packed) (nodeIndex : Nat → Nat → Nat) (leaf : Nat) (node : Node) (path : List Span) : Node :=
  path.zipIdx.foldl (fun node (sibling, z) ↦
    let index := nodeIndex (z + 1) (leaf / 2 ^ (z + 1))
    if leaf / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node sibling.node
    else parentHash header (z + 1) index sibling.node node) node

abbrev Opening := (Nat × Span) × Nat

def forsLeafBlock (header : Packed) (x : Opening) : Packed :=
  chainBlock (withHeight header 0) (forsIndex x.2 0 x.1.1) (x.1.2.take N).node

/-- All openings share the level address, stride between trees, and offset
of the next sibling within the signature. -/
def forsParentBlock (template : Packed) (offset stride divisor parentDivisor : Nat)
    (x : Opening) (node : Node) : Packed :=
  let sibling := ((x.1.2.drop offset).take N).node
  let s := x.1.1
  let index := x.2 * stride + s / parentDivisor
  if s / divisor % 2 = 0 then parentBlock template index node sibling
  else parentBlock template index sibling node

@[inline] def forsLevel (header : Packed) (z : Nat) : Opening → Node → Packed :=
  let h := z + 1
  forsParentBlock (withHeight header h) (h * N) (2 ^ (A - h)) (2 ^ z) (2 ^ h)

def forsClimb (header : Packed) (x : Opening) : Nat → Nat → Node → Node
  | _, 0, node => node
  | z, n + 1, node =>
    forsClimb header x (z + 1) n (digestNode (permute (forsLevel header z x node)))

/-- Step through equally sized FORS paths without constructing lists of
sibling spans or height indices. The leaf occupies the first N bytes. -/
def forsClimb8 (header : Packed) (xs : Eight Opening) : Nat → Nat → Eight Node → Eight Node
  | _, 0, nodes => nodes
  | z, n + 1, nodes =>
    forsClimb8 header xs (z + 1) n (hashEight (xs.zipWith (forsLevel header z) nodes))

def openingRoot (header : Packed) (x : Opening) : Node :=
  forsClimb header x 0 A (digestNode (permute (forsLeafBlock header x)))

def openingRoots8 (header : Packed) (xs : Eight Opening) : Eight Node :=
  forsClimb8 header xs 0 A (hashEight (xs.map (forsLeafBlock header)))

def openingRoots (header : Packed) : List Opening → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := openingRoots8 header ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (openingRoots header rest))
  | rest => rest.map (openingRoot header)

def forsRoot (P : Bytes) (tree keypair : Nat) (indices : List Nat) (sig : Span) : Node :=
  let header := verifyHeader P 0 tree FORS_TREE keypair
  let openings := (indices.zip (sig.chunks ((A + 1) * N))).zipIdx
  let roots := openingRoots header openings
  VerifyCompression.forsAt P tree keypair roots

/-- Consume the path in order, updating the child index at each level.
The next index is also the address of the parent being computed. -/
def climbPath (header : Packed) (z index : Nat) (value : Node) (path : Span) : Node :=
  if path.size = 0 then value else
    let sibling := (path.take N).node
    let parent := index / 2
    let next := if index % 2 = 0 then parentHash header (z + 1) parent value sibling
      else parentHash header (z + 1) parent sibling value
    climbPath header (z + 1) parent next (path.drop N)
termination_by path.size
decreasing_by simp only [Span.drop, N]; omega

def layerRoot (P : Bytes) (index layer : Nat) (message : Node) (sig : Span) : Option Node := do
  let (tree, leaf) := position index layer
  let pk ← wotsRoot P layer tree leaf message (sig.take (4 + V * N))
  let header := verifyHeader P layer tree TREE 0
  some (climbPath header 0 leaf pk (sig.drop (4 + V * N)))

def rootMatches (node : Node) (expected : Bytes) : Bool :=
  let root := (Span.ofBytes expected).node
  node.lo == root.lo && node.mid == root.mid && (node.hi &&& 0xFFFFFFFF) == (root.hi &&& 0xFFFFFFFF)

def verify : Bytes → Bytes → Span → Bool :=
  Driver.verifyDigest (F := Id) Fast.digest Span.size Span.take Span.drop Span.toBytes rootMatches layerRoot forsRoot

end leanSphincs.Fast.ViewVerify
