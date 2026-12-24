module

public import Fast.VerifyCompression
public import Proof.Fast.VerifyHeader
public import HashSigTools.Proof.Compression

@[expose] public section

namespace leanSphincs.Fast.VerifyCompression

open Spec FastKeccak

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wotsDigest_eq (header : Bytes) (nodes : List Node) :
    wotsDigest header nodes = Compression.digest header nodes := by
  unfold wotsDigest
  split
  · rename_i h
    split
    · rw [Compression.digest, ite_eq_left ⟨h, by simp only [List.length_cons, List.length_nil]⟩]
      rfl
    · rfl
  · rfl

theorem wots_eq (P addr : Bytes) (ends : List Node) :
    wots P addr ends = compress P addr ends := by
  unfold wots compress
  rw [wotsDigest_eq]

section Fors

open FastKeccak.Compression (headerCarry twoBytes prefixWords pairWords shift16)

-- The shared even-node proof keeps these byte identities private.
private theorem byteCases (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

set_option maxHeartbeats 2000000 in
private theorem popWord_roundTrip (w : UInt64) (rest : Bytes) :
    popWord (Compression.wordBytes w ++ rest) = (w, rest) := by
  refine Prod.ext ?_ rfl
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨j, k, hj, hk, rfl⟩ : ∃ j k : Nat, j < 8 ∧ k < 8 ∧ i = 8 * j + k :=
    ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  rcases byteCases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases byteCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Compression.wordBytes, popWord, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

set_option maxHeartbeats 2000000 in
private theorem carry_bytes (a b : UInt8) :
    twoBytes (a.toUInt64 ||| (b.toUInt64 <<< 8)) = [a, b] := by
  simp only [twoBytes, List.cons.injEq, and_true]
  constructor <;>
  · apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem header_split (header : Bytes) (h : header.length = 42) :
    header.take 40 ++ twoBytes (headerCarry header) = header := by
  obtain ⟨a, b, hd⟩ : ∃ a b, header.drop 40 = [a, b] := by
    match hl : header.drop 40 with
    | [a, b] => exact ⟨a, b, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ =>
      have := congrArg List.length hl
      simp [List.length_drop, h] at this
  have ha : header.getD 40 0 = a := by
    have := congrArg (·[0]?) hd
    simp only [List.getElem?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  have hb : header.getD 41 0 = b := by
    have := congrArg (·[1]?) hd
    simp only [List.getElem?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  rw [headerCarry, ha, hb, carry_bytes, ← hd, List.take_append_drop]

private def lastSix (c hi : UInt64) : Bytes :=
  twoBytes c ++ [hi.toUInt8, (hi >>> 8).toUInt8, (hi >>> 16).toUInt8, (hi >>> 24).toUInt8]

set_option maxHeartbeats 2000000 in
private theorem tail_bytes (c hi : UInt64) :
    Compression.wordBytes (forsTail c hi) = lastSix c hi ++ [1, 0] := by
  simp only [Compression.wordBytes, lastSix, twoBytes, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    rcases byteCases i hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [forsTail, join, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

-- Split the proof at each rate boundary so that the permutation stays opaque.
private def finish (s : Packed) (ws : List UInt64) (c hi : UInt64) : Packed :=
  match ws with
  | [a,b,d,e,f,g,h,i,j,k,l,m,n] =>
    absorb s a b d e f g h i j k l m n (forsTail c hi) 0 0 0x8000000000000000
  | _ => absorbPacked 0 s (ws.flatMap Compression.wordBytes ++ lastSix c hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem finish_eq (s : Packed) (ws : List UInt64) (c hi : UInt64) :
    finish s ws c hi = absorbPacked 0 s (ws.flatMap Compression.wordBytes ++ lastSix c hi) := by
  unfold finish
  split
  · rename_i a b d e f g h i j k l m n
    have pad : Keccak.padBlock Keccak.padFirst
        ([a,b,d,e,f,g,h,i,j,k,l,m,n].flatMap Compression.wordBytes ++ lastSix c hi) =
        [a,b,d,e,f,g,h,i,j,k,l,m,n,forsTail c hi,0,0,0x8000000000000000].flatMap
          Compression.wordBytes := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, tail_bytes]
      rfl
    rw [absorbPacked, absorbWithPad, pad]
    simp only [List.flatMap_cons, List.flatMap_nil, popRate, popWord_roundTrip]
    rfl
  · rfl

private def blocks : Nat → Packed → List UInt64 → UInt64 → UInt64 → Packed
  | 0, s, ws, c, hi => finish s ws c hi
  | n+1, s, a :: b :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: o :: p :: q ::
      r :: t :: rest, c, hi =>
    blocks n (absorb s a b d e f g h i j k l m o p q r t) rest c hi
  | n+1, s, ws, c, hi => absorbPacked (n+1) s (ws.flatMap Compression.wordBytes ++ lastSix c hi)

private theorem blocks_eq (n : Nat) (s : Packed) (ws : List UInt64) (c hi : UInt64) :
    blocks n s ws c hi =
      absorbPacked n s (ws.flatMap Compression.wordBytes ++ lastSix c hi) := by
  induction n, s, ws, c, hi using blocks.induct with
  | case1 => exact finish_eq ..
  | case2 =>
    rename_i ih
    rw [blocks, ih]
    simp only [absorbPacked, absorbWithPad, List.flatMap_cons, List.append_assoc,
      popRate, popWord_roundTrip, absorb]
  | case3 => rw [blocks.eq_3 _ _ _ _ _ (by assumption)]

private def packedFors (header : Bytes) (xs : List Node) (last : Node) : Keccak.Digest256 :=
  let (ws, c) := shift16 (headerCarry header) (pairWords xs ++ [last.lo, last.mid])
  packedDigest (blocks 2 (pack (Vector.replicate 25 0)) (prefixWords 5 header ws) c last.hi)

private theorem packedFors_eq (header : Bytes) (xs : List Node) (last : Node)
    (hh : header.length = 42) (hx : xs.length = 16) :
    packedFors header xs last = Compression.digest header (xs ++ [last]) := by
  unfold packedFors
  have hs := Compression.shift16_eq (headerCarry header) (pairWords xs ++ [last.lo, last.mid])
  rw [List.flatMap_append, Compression.pairWords_eq xs (by omega)] at hs
  generalize shift16 (headerCarry header) (pairWords xs ++ [last.lo, last.mid]) = w at hs ⊢
  obtain ⟨ws, c⟩ := w
  dsimp only at hs ⊢
  rw [blocks_eq, Compression.digest_eq, keccak256Short_eq, ← keccak256Packed_eq]
  have hw (x : Node) : (Compression.writeNode x).length = 20 := rfl
  have len : (header ++ (xs ++ [last]).flatMap Compression.writeNode).length / Keccak.rate = 2 := by
    have size (ys : List Node) : (ys.flatMap Compression.writeNode).length = ys.length * 20 := by
      induction ys with
      | nil => rfl
      | cons x ys ih => simp only [List.flatMap_cons, List.length_append, hw, ih, List.length_cons]; omega
    rw [List.length_append, hh, size, List.length_append, hx, List.length_singleton, Keccak.rate]
  unfold keccak256Packed
  rw [len]
  have he : (prefixWords 5 header ws).flatMap Compression.wordBytes ++ lastSix c last.hi =
      header ++ (xs ++ [last]).flatMap Compression.writeNode := by
    rw [Compression.prefixWords_eq _ _ _ (by omega), List.append_assoc, lastSix,
      ← List.append_assoc (ws.flatMap _), hs, ← List.append_assoc, ← List.append_assoc, header_split _ hh]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, Compression.writeNode]
  rw [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem forsDigest_eq (header : Bytes) (nodes : List Node) :
    forsDigest header nodes = Compression.digest header nodes := by
  unfold forsDigest
  split
  · rename_i h
    split
    · rename_i a b c d e f g i j k l m n o p q r
      exact packedFors_eq header [a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q] r h rfl
    · rfl
  · rfl

end Fors

theorem fors_eq (P addr : Bytes) (roots : List Node) :
    fors P addr roots = compress P addr roots := by
  unfold fors compress
  rw [forsDigest_eq]

theorem wotsAt_eq (P : Bytes) (layer tree leaf : Nat) (ends : List Node) :
    wotsAt P layer tree leaf ends = compress P (adrs layer tree WOTS_PK leaf) ends :=
  by rw [wotsAt, compressionAddress_eq, wots_eq]

theorem forsAt_eq (P : Bytes) (tree keypair : Nat) (roots : List Node) :
    forsAt P tree keypair roots = compress P (adrs 0 tree FORS_ROOTS keypair) roots :=
  by rw [forsAt, compressionAddress_eq, fors_eq]

end leanSphincs.Fast.VerifyCompression
