module

public import Proof.Spec.Twin

@[expose] public section

open leanSphincs.Spec

namespace leanSphincs.Spec.Migration

def oracleHashes : Hashes Perm := ⟨keccak256, shake256⟩

theorem merkle_specializes (node : Nat → Nat → Bytes → Perm Bytes)
    (height : Nat) (leaves : List Bytes) :
    merkle node height leaves = Gen.merkle node height leaves := by
  induction height with
  | zero => rfl
  | succ height ih => rw [merkle, Gen.merkle, ih]

theorem counter_specializes (P : Bytes) (layer tree leaf : Nat) (M : Bytes)
    (attempts c : Nat) :
    wotsCounter P layer tree leaf M attempts c =
      Gen.wotsCounter oracleHashes P layer tree leaf M attempts c := by
  induction attempts generalizing c with
  | zero => rfl
  | succ attempts ih =>
    rw [wotsCounter, Gen.wotsCounter, ih]
    rfl

theorem randomizer_specializes (sk : SecretKey) (m : Bytes) (attempts R : Nat) :
    randomizer sk m attempts R = Gen.randomizer oracleHashes sk m attempts R := by
  induction attempts generalizing R with
  | zero => rfl
  | succ attempts ih =>
    rw [randomizer, Gen.randomizer, ih]
    rfl

theorem wotsSign_specializes (P S : Bytes) (layer tree leaf : Nat) (m : Bytes) :
    wotsSign P S layer tree leaf m = Gen.wotsSign oracleHashes P S layer tree leaf m := by
  simp only [wotsSign, Gen.wotsSign, counter_specializes]
  rfl

theorem forsSign_specializes (P S : Bytes) (tree leaf : Nat) (indices : List Nat) :
    forsSign P S tree leaf indices = Gen.forsSign oracleHashes P S tree leaf indices := by
  simp only [forsSign, Gen.forsSign, merkle_specializes]
  rfl

theorem signLayer_specializes (sk : SecretKey) (index layer : Nat) (m : Bytes) :
    signLayer sk index layer m = Gen.signLayer oracleHashes sk index layer m := by
  simp only [signLayer, Gen.signLayer, wotsSign_specializes, merkle_specializes]
  rfl

theorem keygen_specializes (seed : Bytes) (b : Nat) :
    keygen seed b = Gen.keygen oracleHashes seed b := by
  simp only [keygen, Gen.keygen, merkle_specializes]
  rfl

theorem sign_specializes (sk : SecretKey) (m : Bytes) :
    sign sk m = Gen.sign oracleHashes sk m := by
  simp only [sign, Gen.sign, randomizer_specializes, forsSign_specializes, signLayer_specializes]
  rfl

theorem verify_specializes :
    @verify = @Gen.verify Perm _ oracleHashes := rfl

end leanSphincs.Spec.Migration
