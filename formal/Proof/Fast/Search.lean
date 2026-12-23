module

public import Fast.Search
public import HashSigTools.Proof.Eight
public import Proof.Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast.Search

open Spec FastKeccak

private theorem be_split (x : Nat) :
    be N x = be 18 (x / 65536) ++ be 2 (x % 65536) := by
  have hlo : be 2 (x % 65536) = be 2 x := by
    change [(x % 65536 / 256).toUInt8, (x % 65536 / 1).toUInt8] =
      [(x / 256).toUInt8, (x / 1).toUInt8]
    simp only [Nat.div_one]
    congr 1
    · apply UInt8.toNat_inj.mp
      change x % 65536 / 256 % 256 = x / 256 % 256
      omega
    · congr 1
      apply UInt8.toNat_inj.mp
      change x % 65536 % 256 = x % 256
      omega
  rw [hlo]
  unfold be
  rw [show N = 2 + 18 by rfl, List.range_add, List.reverse_append, List.map_append,
    ← List.map_reverse, List.map_map]
  simp only [Function.comp_def, Nat.pow_add, Nat.div_div_eq_div_mul, Nat.reducePow]

set_option maxHeartbeats 850000 in
private theorem setLow_eq (headBytes suffix : Bytes) (low : Nat)
    (hh : headBytes.length = 18) (hs : 20 + suffix.length = 120) :
    setLow (singleInit (padSingle (headBytes ++ [0, 0] ++ suffix))) low =
      singleInit (padSingle (headBytes ++ be 2 low ++ suffix)) := by
  have hl : be 2 low = [(low / 256).toUInt8, low.toUInt8] := by
    change [(low / 256).toUInt8, (low / 1).toUInt8] = _
    rw [Nat.div_one]
  rw [hl]
  have hlen (a b : UInt8) : (headBytes ++ [a, b] ++ suffix).length = 120 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hh]
    omega
  have hpad (a b : UInt8) : (headBytes ++ [a, b] ++ suffix).length < 135 := by
    rw [hlen]; decide
  simp only [setLow, singleInit, loadBlock, readWord, padSingle_byte _ (hpad _ _), hlen,
    byte_list, List.getElem?_append, List.length_append, List.length_cons, List.length_nil, hh]
  simp [UInt64.or_assoc]
  simp only [or_left_comm64, UInt64.or_comm]

private def trial (sk : SecretKey) (m : Bytes) (r : Nat) : Nat :=
  (position (Id.run (Gen.digest hashes (be N r) sk.P sk.root m)).1 2).2

private theorem topLeaf_eq (s : Packed) :
    let d := digestBytes (packedDigest s)
    topLeaf s = (position (toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 +
      (d.getD 26 0).toNat % 2 ^ 5) 2).2 := by
  dsimp only [topLeaf, toNat, digestBytes, packedDigest, wordBytes, position]
  change _ = ((256 * (256 * (256 * (0 + (s.a02 >>> 48).toUInt8.toNat) + (s.a02 >>> 56).toUInt8.toNat) +
    (s.a03 >>> 0).toUInt8.toNat) + (s.a03 >>> 8).toUInt8.toNat) % 33554432 * 32 +
    (s.a03 >>> 16).toUInt8.toNat % 32) / 1024 % 1048576
  rw [Nat.zero_add, UInt64.shiftRight_zero]

private theorem trial_eq (sk : SecretKey) (m : Bytes) (r : Nat)
    (h : N + sk.P.length + sk.root.length + FRAME.length + m.length = 120) :
    topLeaf (permute (setLow (template sk m (r / 65536)) (r % 65536))) = trial sk m r := by
  let suffix := sk.P ++ sk.root ++ FRAME ++ m
  have hs : 20 + suffix.length = 120 := by
    simp only [suffix, List.length_append]
    unfold N at h
    omega
  have hd : (be N r ++ suffix).length = 120 := by rw [List.length_append, be_length]; exact hs
  have hb : setLow (template sk m (r / 65536)) (r % 65536) =
      singleInit (padSingle (be N r ++ suffix)) := by
    rw [be_split, ← setLow_eq _ _ _ (be_length _ _) hs]
    simp only [template, suffix, List.append_assoc]
  rw [hb, topLeaf_eq]
  unfold trial Gen.digest
  simp only [hashes, Bind.bind, Pure.pure, Id.run]
  rw [show be N r ++ sk.P ++ sk.root ++ FRAME ++ m = be N r ++ suffix by
    simp only [suffix, List.append_assoc]]
  simp only [keccak256Short, hd, show 120 < 128 by decide, ↓reduceIte, sparseInit_eq _ (hd ▸ (by decide : 120 < 128))]

attribute [local irreducible] trial template topLeaf permute Gen.digest

private theorem batch_eq (sk : SecretKey) (m : Bytes) (r : Nat)
    (h : N + sk.P.length + sk.root.length + FRAME.length + m.length = 120)
    (hl : r % 65536 < 65528) :
    batch (template sk m (r / 65536)) (r % 65536) =
      ⟨⟨trial sk m r, trial sk m (r + 1), trial sk m (r + 2), trial sk m (r + 3)⟩,
       ⟨trial sk m (r + 4), trial sk m (r + 5), trial sk m (r + 6), trial sk m (r + 7)⟩⟩ := by
  have lane (i : Nat) (hi : i < 8) :
      topLeaf (permute (setLow (template sk m (r / 65536)) (r % 65536 + i))) =
        trial sk m (r + i) := by
    rw [← trial_eq _ _ _ h, show (r + i) / 65536 = r / 65536 by omega,
      show (r + i) % 65536 = r % 65536 + i by omega]
  simp only [batch, Eight.permute8_eq, Eight.map, Four.map, trial_eq sk m r h,
    lane 1 (by decide), lane 2 (by decide), lane 3 (by decide), lane 4 (by decide),
    lane 5 (by decide), lane 6 (by decide), lane 7 (by decide)]

private theorem step (sk : SecretKey) (m : Bytes) (n r : Nat) :
    Gen.randomizer hashes sk m (n + 1) r =
      if trial sk m r < 2 ^ sk.b then found sk m r
      else Gen.randomizer hashes sk m n ((r + 1) % 2 ^ (8 * N)) := by
  rw [Gen.randomizer]
  unfold trial found
  simp only [Bind.bind, Id.run, Pure.pure]
  cases Gen.digest hashes (be N r) sk.P sk.root m <;> rfl

theorem loop_eq (sk : SecretKey) (m : Bytes) (n r : Nat)
    (h : N + sk.P.length + sk.root.length + FRAME.length + m.length = 120)
    (hr : r < 2 ^ (8 * N)) :
    loop sk m n r (template sk m (r / 65536)) = Gen.randomizer hashes sk m n r := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 =>
      rw [loop]
      dsimp only
      split
      · rename_i hl
        have h8 : r + 8 < 2 ^ (8 * N) := by
          simp only [N, Nat.reduceMul, Nat.reducePow] at hr ⊢
          omega
        have ht := ih n (by omega) (r + 8) h8
        rw [show (r + 8) / 65536 = r / 65536 by omega] at ht
        rw [batch_eq _ _ _ h hl, ht]
        simp (disch := omega) only [step, Nat.add_assoc, Nat.reduceAdd, Nat.mod_eq_of_lt]
      · rw [trial_eq _ _ _ h, step, ih (n + 7) (by omega) _ (Nat.mod_lt _ (by decide))]

end leanSphincs.Fast.Search

namespace leanSphincs.Fast

open Spec

theorem randomizer_eq (sk : SecretKey) (m : Bytes) (limit start : Nat) :
    randomizer sk m limit start = Gen.randomizer hashes sk m limit start := by
  unfold randomizer
  split
  · rename_i h
    exact Search.loop_eq _ _ _ _ h.2.2.2 h.2.2.1
  · rfl

end leanSphincs.Fast
