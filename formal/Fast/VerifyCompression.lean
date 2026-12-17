module

public import Fast.LeafBatch
public import Fast.VerifyHeader

@[expose] public section

namespace leanSphincs.Fast.VerifyCompression

open Spec FastKeccak FastKeccak.Leaf8

/-- Each complete group of eight 18-byte nodes occupies 18 lanes. -/
def popGroup : List Node → Packed × List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    (packEndpoints ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩, rest)
  | _ => (pack (Vector.replicate 25 0), [])

def absorb : (n : Nat) → Packed → Blocks n → Packed
  | 0, state, b => permute (xorRate state b)
  | n + 1, state, bs => absorb n (permute (xorRate state bs.1)) bs.2

/-- Verification uses the same six blocks as the leaf generator, with
four complete groups of eight endpoints and four final endpoints. -/
@[inline] def wotsPacked (header : Packed) (ends : List Node) (fallback : Unit → Node) : Node :=
  let (a, r) := popGroup ends
  let (b, r) := popGroup r
  let (c, r) := popGroup r
  let (d, r) := popGroup r
  match r with
  | [e, f, g, h] =>
    let bs := LeafBatch.compressionBlocks header a b c d ⟨e, f, g, h⟩
    digestNode (absorb 5 (pack (Vector.replicate 25 0)) bs)
  | _ => fallback ()

def wots (P addr : Bytes) (ends : List Node) : Node :=
  let header := P ++ addr
  if header.length = 40 ∧ ends.length = 36 then
    wotsPacked (readHeader header) ends fun _ ↦ compress P addr ends
  else compress P addr ends

def wotsAt (P : Bytes) (layer tree leaf : Nat) (ends : List Node) : Node :=
  if P.length = N ∧ ends.length = 36 then
    wotsPacked (verifyHeader P layer tree WOTS_PK leaf) ends fun _ ↦
      compress P (adrs layer tree WOTS_PK leaf) ends
  else compress P (adrs layer tree WOTS_PK leaf) ends

/-- Five header lanes and 36 FORS root lanes fill two blocks and
seven lanes of the padded third block. -/
def forsBlocks (pk a b : Packed) : Blocks 2 :=
  (⟨pk.a00, pk.a01, pk.a02, pk.a03, pk.a04, a.a00, a.a01, a.a02, a.a03,
    a.a04, a.a05, a.a06, a.a07, a.a08, a.a09, a.a10, a.a11, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨a.a12, a.a13, a.a14, a.a15, a.a16, a.a17, b.a00, b.a01, b.a02,
    b.a03, b.a04, b.a05, b.a06, b.a07, b.a08, b.a09, b.a10, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨b.a11, b.a12, b.a13, b.a14, b.a15, b.a16, b.a17, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)

@[inline] def forsPacked (header : Packed) (roots : List Node) : Node :=
  let (a, r) := popGroup roots
  let (b, _) := popGroup r
  digestNode (absorb 2 (pack (Vector.replicate 25 0)) (forsBlocks header a b))

def fors (P addr : Bytes) (roots : List Node) : Node :=
  let header := P ++ addr
  if header.length = 40 ∧ roots.length = 16 then forsPacked (readHeader header) roots
  else compress P addr roots

def forsAt (P : Bytes) (tree keypair : Nat) (roots : List Node) : Node :=
  if P.length = N ∧ roots.length = 16 then
    forsPacked (verifyHeader P 0 tree FORS_ROOTS keypair) roots
  else compress P (adrs 0 tree FORS_ROOTS keypair) roots

end leanSphincs.Fast.VerifyCompression
