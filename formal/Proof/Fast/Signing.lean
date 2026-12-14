module

public import Fast.Signing

@[expose] public section

namespace leanSphincs.Fast

open Spec

@[simp] theorem PreparedKey.toSecretKey_ofSecretKey (key : SecretKey) :
    (ofSecretKey key).toSecretKey = key := by
  cases key
  simp [toSecretKey, ofSecretKey, List.map_map, Function.comp_def]

theorem prepare_eq (seed : Bytes) (height : Nat) :
    (prepare seed height).map id PreparedKey.toSecretKey = Id.run (Gen.keygen hashes seed height) := by
  unfold prepare
  cases Gen.keygen hashes seed height
  simp

private theorem topPath_eq (key : PreparedKey) (leaf : Nat) :
    key.topPath leaf =
      ((List.range key.b).map fun z ↦ (key.toSecretKey.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []).flatten := by
  unfold PreparedKey.topPath PreparedKey.toSecretKey
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases key.kept[z]? <;> simp

private theorem randomizer_seedKey (key : PreparedKey) (m : Bytes) (attempts R : Nat) :
    Gen.randomizer hashes key.seedKey m attempts R = Gen.randomizer hashes key.toSecretKey m attempts R := by
  induction attempts generalizing R with
  | zero => rfl
  | succ attempts ih =>
    simp only [Gen.randomizer, PreparedKey.seedKey, PreparedKey.toSecretKey]
    generalize Gen.digest hashes (be N R) key.P key.root m = d
    rcases d with ⟨index, indices⟩
    simp only [Bind.bind, Pure.pure]
    by_cases h : (position index 2).2 < 2 ^ key.b
    · simp [h]
    · simpa only [PreparedKey.seedKey, PreparedKey.toSecretKey, h, ↓reduceIte] using ih ((R + 1) % 2 ^ (8 * N))

private theorem lower_signLayer (key : PreparedKey) (index layer : Nat) (M : Bytes) (hl : layer < 2) :
    Gen.signLayer hashes key.seedKey index layer M = Gen.signLayer hashes key.toSecretKey index layer M := by
  simp only [Gen.signLayer, PreparedKey.seedKey, PreparedKey.toSecretKey, hl, ↓reduceIte]

attribute [local irreducible] Gen.wotsSign Gen.wotsPk Gen.merkle in
private theorem signTop_eq (key : PreparedKey) (index : Nat) (message : Bytes) :
    (signTop key index message).map (fun sig ↦ (sig, key.root)) =
      Gen.signLayer hashes key.toSecretKey index 2 message := by
  unfold signTop Gen.signLayer
  rcases position index 2 with ⟨tree, leaf⟩
  have hp : key.toSecretKey.P = key.P := rfl
  have hs : key.toSecretKey.S = key.S := rfl
  have hb : key.toSecretKey.b = key.b := rfl
  have hr : key.toSecretKey.root = key.root := rfl
  have hsur : key.toSecretKey.surrogates = key.surrogates := rfl
  simp only [Bind.bind, Id.run, Pure.pure, hp, hs, hb, hr, hsur, Nat.lt_irrefl, ↓reduceIte, topPath_eq]
  cases Gen.wotsSign hashes key.P key.S 2 tree leaf message <;> rfl

attribute [local irreducible] hashes Gen.randomizer Gen.forsSign Gen.signLayer signTop in
set_option maxHeartbeats 400000 in
theorem signPrepared_eq (key : PreparedKey) (m : Bytes) :
    signPrepared key m = Id.run (Gen.sign hashes key.toSecretKey m) := by
  unfold signPrepared Gen.sign
  have hp : key.toSecretKey.P = key.P := rfl
  have hs : key.toSecretKey.S = key.S := rfl
  have hprf : key.toSecretKey.prf = key.prf := rfl
  simp only [hp, hs, hprf, randomizer_seedKey, lower_signLayer _ _ 0 _ (by decide),
    lower_signLayer _ _ 1 _ (by decide), Bind.bind, Pure.pure, Id.run]
  by_cases hm : m.length ≠ MSG_LEN
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    generalize hashes.keccak256 (key.prf ++ key.P ++ FRAME ++ m) = output
    rcases Gen.randomizer hashes key.toSecretKey m ATTEMPTS (toNat (output.take N)) with _ | ⟨R, index, indices⟩
    · rfl
    dsimp only
    generalize Gen.forsSign hashes key.P key.S (position index 0).1 (position index 0).2 indices = fors
    rcases fors with ⟨M, fors⟩
    dsimp only
    rcases Gen.signLayer hashes key.toSecretKey index 0 M with _ | ⟨s0, M0⟩
    · rfl
    dsimp only
    rcases Gen.signLayer hashes key.toSecretKey index 1 M0 with _ | ⟨s1, M1⟩
    · rfl
    dsimp only
    rw [← signTop_eq]
    cases signTop key index M1 <;> rfl

end leanSphincs.Fast
