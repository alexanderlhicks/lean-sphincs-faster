module

public import Fast.Tree

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

@[inline] def headerWord (a b c d e f g h : UInt8) : UInt64 :=
  a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
    (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)

/-- The seed ends halfway through lane 2. The address uses big-endian bytes,
including the tree index spanning lanes 2 and 3. -/
def verifyHeader (P : Bytes) (layer tree kind keypair : Nat) : Packed :=
  match P with
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t] =>
    ⟨headerWord a b c d e f g h, headerWord i j k l m n o p,
     headerWord q r s t layer.toUInt8 (tree >>> 56).toUInt8 (tree >>> 48).toUInt8 (tree >>> 40).toUInt8,
     headerWord (tree >>> 32).toUInt8 (tree >>> 24).toUInt8 (tree >>> 16).toUInt8
       (tree >>> 8).toUInt8 tree.toUInt8 kind.toUInt8 (keypair >>> 24).toUInt8 (keypair >>> 16).toUInt8,
     (keypair >>> 8).toUInt8.toUInt64 ||| (keypair.toUInt8.toUInt64 <<< 8),
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  | _ => singleInit (treePrefix P layer tree kind keypair).toArray

/-- The two trailing address words for WOTS_PK and FORS_ROOTS are zero. -/
def compressionAddress (layer tree kind keypair : Nat) : Bytes :=
  [layer.toUInt8, (tree >>> 56).toUInt8, (tree >>> 48).toUInt8, (tree >>> 40).toUInt8,
   (tree >>> 32).toUInt8, (tree >>> 24).toUInt8, (tree >>> 16).toUInt8, (tree >>> 8).toUInt8,
   tree.toUInt8, kind.toUInt8, (keypair >>> 24).toUInt8, (keypair >>> 16).toUInt8,
   (keypair >>> 8).toUInt8, keypair.toUInt8, 0,0,0,0,0,0,0,0]

end leanSphincs.Fast
