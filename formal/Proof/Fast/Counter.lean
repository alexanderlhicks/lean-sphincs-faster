module

public import Fast.Counter
public import HashSigTools.Proof.Eight
public import HashSigTools.Proof.Leaf8
public import Proof.Fast.Nodes
import Proof.Spec.BridgeSign

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

private theorem nibbles_eq (d : Bytes) (hd : d.length = 32) (n : Nat) (hn : n ≤ 32) :
    ((d.take n).flatMap fun b ↦ [b.toNat / 16, b.toNat % 16]) =
      (List.range (2 * n)).map fun i ↦ toNat d / 2 ^ (256 - 4 * (i + 1)) % 16 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < d.length := by omega
    have hb := d[n].toNat_lt
    have ht := sign_toNat_take d (n + 1)
    rw [List.take_succ_eq_append_getElem h, sign_toNat_append, hd,
      List.length_singleton, Nat.pow_one, show toNat [d[n]] = d[n].toNat by simp [toNat]] at ht
    have he : 2 ^ (256 - 4 * (2 * n + 1)) = 256 ^ (32 - (n + 1)) * 16 := by
      rw [show 256 - 4 * (2 * n + 1) = 8 * (32 - (n + 1)) + 4 by omega, Nat.pow_add, Nat.pow_mul]
    have ho : 2 ^ (256 - 4 * (2 * n + 1 + 1)) = 256 ^ (32 - (n + 1)) := by
      rw [show 256 - 4 * (2 * n + 1 + 1) = 8 * (32 - (n + 1)) by omega, Nat.pow_mul]
    rw [List.take_succ_eq_append_getElem h, List.flatMap_append, ih (by omega),
      Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append, he, ho, ← Nat.div_div_eq_div_mul, ← ht]
    congr 2 <;> first | omega | (congr 1; omega)

private theorem digestDigits_eq (d : Keccak.Digest256) :
    digestDigits d = ((digestBytes d).take N).flatMap fun b ↦ [b.toNat / 16, b.toNat % 16] := by
  have hd : #v[d[0], d[1], d[2], d[3]] = d := by
    apply Vector.ext
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  conv => rhs; rw [← hd]
  rfl

theorem digits_eq (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) :
    digits P layer tree leaf M counter = Gen.digits hashes P layer tree leaf M counter := by
  have len (d : Keccak.Digest256) : (digestBytes d).length = 32 := by
    simp [digestBytes, List.length_flatMap, wordBytes]
  unfold digits
  rw [digestDigits_eq]
  exact nibbles_eq _ (len _) N (by decide)

private theorem setCounter_eq (data : Bytes) (h : data.length = 62) (c : Nat) :
    setCounter (singleInit data.toArray) c = sparseInit (data ++ be 4 c) := by
  have hout (i : Nat) (hi : 62 ≤ i) : data[i]? = none :=
    List.getElem?_eq_none (by omega)
  simp only [setCounter, singleInit, sparseInit, loadBlock, readWord, List.push_toArray,
    List.size_toArray, List.length_append, h, be_length, byte_list, List.getElem?_append]
  simp (disch := decide) [be4_bytes, hout, UInt64.or_assoc]
  exact ⟨rfl, rfl⟩

theorem counterDigest_eq (data : Bytes) (c : Nat) :
    counterDigest (counterTemplate data) c = keccak256Short (data ++ be 4 c) := by
  unfold counterTemplate
  split
  · rename_i h
    have hd : (data ++ be 4 c).length < 128 := by simp [h, be_length]
    simp only [counterDigest, setCounter_eq _ h, keccak256Short, hd, ↓reduceIte]
  · rfl

private theorem byteWeight_eq (b : UInt8) :
    byteWeight b = UInt16.ofNat (b.toNat / 16 + b.toNat % 16) := by
  simp [byteWeight, weights]

private theorem highDigit_lt (b : UInt8) : b.toNat / 16 < 16 := by
  have := b.toNat_lt
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem digestWeight_eq (d : Keccak.Digest256) : digestWeight d = (digestDigits d).sum := by
  simp only [digestWeight, laneWeight, wordWeight, byteWeight_eq, ← UInt16.ofNat_add,
    UInt16.toNat_ofNat', Nat.add_assoc]
  rw [Nat.mod_eq_of_lt (by
    apply Nat.lt_of_le_of_lt
    · repeat' first | apply Nat.add_le_add | exact Nat.le_of_lt (highDigit_lt _)
                    | exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
    · decide)]
  rfl

attribute [local irreducible] packedDigest permute permute4 digestWeight digestDigits

private theorem counterDigest4_eq (template : Sum Packed Bytes) (c : Nat) :
    counterDigest4 template c = ⟨counterDigest template c, counterDigest template (c + 1),
      counterDigest template (c + 2), counterDigest template (c + 3)⟩ := by
  cases template with
  | inl block => simp only [counterDigest4, permute4_eq, Four.map, counterDigest]
  | inr data => rfl

private theorem counterLoop4_step (template : Sum Packed Bytes) (n c : Nat) :
    counterLoop4 template (n + 4) c =
    let ds := counterDigest4 template c
    if digestWeight ds.a = T then some (c, digestDigits ds.a)
    else if digestWeight ds.b = T then some (c + 1, digestDigits ds.b)
    else if digestWeight ds.c = T then some (c + 2, digestDigits ds.c)
    else if digestWeight ds.d = T then some (c + 3, digestDigits ds.d)
    else counterLoop4 template n (c + 4) := rfl

attribute [local irreducible] counterDigest counterDigest4 in
theorem counterLoop4_eq (template : Sum Packed Bytes) (n c : Nat) :
    counterLoop4 template n c = counterLoop template n c := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | n + 4 =>
      rw [counterLoop4_step]
      simp only [counterDigest4_eq, ih n (by omega), counterLoop, Nat.add_assoc, Nat.reduceAdd]

private theorem lane_counterWide (block : Packed) (c k : Nat) (hk : k < 8) :
    Eight.lane (counterWide (counterTemplates block) c) k = setCounter block (c + k) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem counterWeights8_eq (block : Packed) (c : Nat) :
    counterWeights8 (counterTemplates block) c =
      let w := fun i ↦ digestWeight (counterDigest (.inl block) i)
      ⟨⟨w c, w (c + 1), w (c + 2), w (c + 3)⟩,
       ⟨w (c + 4), w (c + 5), w (c + 6), w (c + 7)⟩⟩ := by
  have h (k : Nat) (hk : k < 8) :
      Eight.lane (Eight.permuteWide (counterWide (counterTemplates block) c)) k =
        permute (setCounter block (c + k)) := by
    rw [Leaf8.lane_permuteWide _ _ hk, lane_counterWide _ _ _ hk]
  have w (k : Nat) (hk : k < 8) :
      (fun s : Packed ↦ laneWeight s.a00 s.a01 s.a02)
        (Eight.lane (Eight.permuteWide (counterWide (counterTemplates block) c)) k) =
        digestWeight (counterDigest (.inl block) (c + k)) := by
    rw [h k hk]
    unfold counterDigest digestWeight packedDigest
    rfl
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  have w3 := w 3 (by decide)
  have w4 := w 4 (by decide)
  have w5 := w 5 (by decide)
  have w6 := w 6 (by decide)
  have w7 := w 7 (by decide)
  rw [Nat.add_zero] at w0
  dsimp only
  rw [← w0, ← w1, ← w2, ← w3, ← w4, ← w5, ← w6, ← w7]
  rfl

private theorem counterLoop8_step (block : Packed) (t : Eight.Wide) (n c : Nat) :
    counterLoop8 block t (n + 8) c =
    let ws := counterWeights8 t c
    if ws.lo.a = T then counterHit block c
    else if ws.lo.b = T then counterHit block (c + 1)
    else if ws.lo.c = T then counterHit block (c + 2)
    else if ws.lo.d = T then counterHit block (c + 3)
    else if ws.hi.a = T then counterHit block (c + 4)
    else if ws.hi.b = T then counterHit block (c + 5)
    else if ws.hi.c = T then counterHit block (c + 6)
    else if ws.hi.d = T then counterHit block (c + 7)
    else counterLoop8 block t n (c + 8) := rfl

set_option maxRecDepth 8192 in
attribute [local irreducible] counterDigest counterWeights8 in
theorem counterLoop8_eq (block : Packed) (n c : Nat) :
    counterLoop8 block (counterTemplates block) n c = counterLoop (.inl block) n c := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact counterLoop4_eq _ _ _
    | n + 8 =>
      rw [counterLoop8_step]
      dsimp only
      rw [counterWeights8_eq]
      simp only [counterHit, ih n (by omega), counterLoop, Nat.add_assoc, Nat.reduceAdd]

theorem wotsCounter_eq (P : Bytes) (layer tree leaf : Nat) (M : Bytes) (attempts counter : Nat) :
    wotsCounter P layer tree leaf M attempts counter = Gen.wotsCounter hashes P layer tree leaf M attempts counter := by
  unfold wotsCounter
  have run (t : Sum Packed Bytes) : runCounter t attempts counter = counterLoop t attempts counter := by
    cases t <;> simp only [runCounter, counterLoop4_eq, counterLoop8_eq, ite_self]
  rw [run]
  clear run
  induction attempts generalizing counter with
  | zero => rfl
  | succ attempts ih =>
    simp only [counterLoop, digestWeight_eq, counterDigest_eq, Gen.wotsCounter, ← digits_eq, digits, Bind.bind, Pure.pure, ih]

end leanSphincs.Fast
