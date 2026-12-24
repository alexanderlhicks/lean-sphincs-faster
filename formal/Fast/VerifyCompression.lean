module

public import Fast.Compression
public import Fast.VerifyHeader

@[expose] public section

namespace leanSphincs.Fast.VerifyCompression

open Spec FastKeccak

/-- Two 20-byte endpoints produce five complete lanes after the previous
two bytes, with two more bytes to carry into the next pair. -/
structure Pair where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  carry : UInt64

@[inline] def join (prev w : UInt64) : UInt64 :=
  (prev &&& (0xFFFF : UInt64)) ||| (w <<< 16)

@[inline] def pair (carry : UInt64) (x y : Node) : Pair :=
  let w2 := (x.hi &&& (0xFFFFFFFF : UInt64)) ||| (y.lo <<< 32)
  let w3 := (y.lo >>> 32) ||| (y.mid <<< 32)
  let w4 := (y.mid >>> 32) ||| (y.hi <<< 32)
  ⟨join carry x.lo, join (x.lo >>> 48) x.mid, join (x.mid >>> 48) w2,
   join (w2 >>> 48) w3, join (w3 >>> 48) w4, w4 >>> 48⟩

@[inline] def absorb (s : Packed) (a b c d e f g h i j k l m n o p q : UInt64) : Packed :=
  permute (xorRate s ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,0,0,0,0,0,0,0,0⟩)

/-- Both layouts start with the header and twelve nodes. After two blocks,
one word and the carry from the sixth pair remain for the third block. -/
@[inline] def firstBlocks (header : Bytes)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Node) : Packed × Pair :=
  let (h0, rest) := popWord header
  let (h1, rest) := popWord rest
  let (h2, rest) := popWord rest
  let (h3, rest) := popWord rest
  let (h4, _) := popWord rest
  let s := pack (Vector.replicate 25 0)
  let p0 := pair (Compression.headerCarry header) v0 v1
  let p1 := pair p0.carry v2 v3
  let p2 := pair p1.carry v4 v5
  let s := absorb s h0 h1 h2 h3 h4 p0.a p0.b p0.c
    p0.d p0.e p1.a p1.b p1.c p1.d p1.e p2.a p2.b
  let p3 := pair p2.carry v6 v7
  let p4 := pair p3.carry v8 v9
  let p5 := pair p4.carry v10 v11
  let s := absorb s p2.c p2.d p2.e p3.a p3.b p3.c p3.d p3.e
    p4.a p4.b p4.c p4.d p4.e p5.a p5.b p5.c p5.d
  (s, p5)

set_option maxRecDepth 8192 in
/-- Five full header words plus 20 pairs give 105 words. Six rate
blocks consume 102. The last three words and two bytes go to the common padder.
The fixed layout is checked against Compression.digest in Proof.Fast.VerifyCompression. -/
def wotsDigest (header : Bytes) (nodes : @& List Node) : Keccak.Digest256 :=
  if header.length = 42 then
    match nodes with
    | v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 ::
      v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: v16 :: v17 :: v18 :: v19 ::
      v20 :: v21 :: v22 :: v23 :: v24 :: v25 :: v26 :: v27 :: v28 :: v29 ::
      v30 :: v31 :: v32 :: v33 :: v34 :: v35 :: v36 :: v37 :: v38 :: v39 :: [] =>
      let (s, p5) := firstBlocks header v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      let p6 := pair p5.carry v12 v13
      let p7 := pair p6.carry v14 v15
      let p8 := pair p7.carry v16 v17
      let p9 := pair p8.carry v18 v19
      let s := absorb s p5.e p6.a p6.b p6.c p6.d p6.e p7.a p7.b
        p7.c p7.d p7.e p8.a p8.b p8.c p8.d p8.e p9.a
      let p10 := pair p9.carry v20 v21
      let p11 := pair p10.carry v22 v23
      let p12 := pair p11.carry v24 v25
      let s := absorb s p9.b p9.c p9.d p9.e p10.a p10.b p10.c p10.d
        p10.e p11.a p11.b p11.c p11.d p11.e p12.a p12.b p12.c
      let p13 := pair p12.carry v26 v27
      let p14 := pair p13.carry v28 v29
      let p15 := pair p14.carry v30 v31
      let s := absorb s p12.d p12.e p13.a p13.b p13.c p13.d p13.e p14.a
        p14.b p14.c p14.d p14.e p15.a p15.b p15.c p15.d p15.e
      let p16 := pair p15.carry v32 v33
      let p17 := pair p16.carry v34 v35
      let p18 := pair p17.carry v36 v37
      let p19 := pair p18.carry v38 v39
      let s := absorb s p16.a p16.b p16.c p16.d p16.e p17.a p17.b p17.c
        p17.d p17.e p18.a p18.b p18.c p18.d p18.e p19.a p19.b
      packedDigest (Compression.finishTail s [p19.c, p19.d, p19.e] p19.carry)
    | _ => Compression.digest header nodes
  else Compression.digest header nodes

def wots (P addr : Bytes) (ends : List Node) : Node :=
  let d := wotsDigest (P ++ addr) ends
  ⟨d[0], d[1], d[2] &&& 0xFFFFFFFF⟩

def wotsAt (P : Bytes) (layer tree leaf : Nat) (ends : List Node) : Node :=
  wots P (compressionAddress layer tree WOTS_PK leaf) ends

/-- The last six bytes before padding are the carry and the high four bytes of root 17. -/
@[inline] def forsTail (carry hi : UInt64) : UInt64 :=
  join carry (hi &&& 0xFFFFFFFF) ||| 0x1000000000000

/-- 42 + 17 × 20 = 382 bytes. After two full blocks the last 110 bytes
occupy thirteen words and the low six bytes of the next word. -/
def forsDigest (header : Bytes) (nodes : @& List Node) : Keccak.Digest256 :=
  if header.length = 42 then
    match nodes with
    | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] =>
      let (s, p5) := firstBlocks header v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      let p6 := pair p5.carry v12 v13
      let p7 := pair p6.carry v14 v15
      let s := absorb s p5.e p6.a p6.b p6.c p6.d p6.e p7.a p7.b p7.c p7.d p7.e
        (join p7.carry v16.lo) (join (v16.lo >>> 48) v16.mid)
        (forsTail (v16.mid >>> 48) v16.hi) 0 0 0x8000000000000000
      packedDigest s
    | _ => Compression.digest header nodes
  else Compression.digest header nodes

def fors (P addr : Bytes) (roots : List Node) : Node :=
  let d := forsDigest (P ++ addr) roots
  ⟨d[0], d[1], d[2] &&& 0xFFFFFFFF⟩

def forsAt (P : Bytes) (tree keypair : Nat) (roots : List Node) : Node :=
  fors P (compressionAddress 0 tree FORS_ROOTS keypair) roots

end leanSphincs.Fast.VerifyCompression
