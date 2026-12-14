module

public import Proof.Spec.ReferenceMigration
public import Proof.Spec.Forward
public import Fast.Verify
public import Proof.Fast.SingleBlock
public import Proof.Fast.Keccak

@[expose] public section

open OracleComp

namespace leanSphincs.Implementation

open leanSphincs.Reference

private theorem round_migration :
    @Reference.Keccak.round = @leanSphincs.Keccak.round := rfl

private theorem permutation_migration :
    @Reference.Keccak.keccakF1600 = @leanSphincs.Keccak.keccakF1600 := by
  unfold Reference.Keccak.keccakF1600 leanSphincs.Keccak.keccakF1600
  have hrc : Reference.Keccak.keccakRC = leanSphincs.Keccak.keccakRC := rfl
  rw [round_migration, hrc]

private theorem absorb_migration (pi : KeccakState → Id KeccakState) (first : UInt8)
    (n : Nat) (s : KeccakState) (data : Bytes) :
    Reference.Keccak.absorbWith pi first n s data = leanSphincs.Keccak.absorbWith pi first n s data := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    simp only [Reference.Keccak.absorbWith, leanSphincs.Keccak.absorbWith, ih]
    rfl

private theorem keccak_migration (data : Bytes) :
    Reference.Keccak.keccak256 data = leanSphincs.Keccak.keccak256 data := by
  unfold Reference.Keccak.keccak256 leanSphincs.Keccak.keccak256
  rw [permutation_migration]
  simp only [Reference.Keccak.keccak256With, leanSphincs.Keccak.keccak256With, absorb_migration]
  rfl

def referenceHashes : Hashes Id :=
  ⟨fun x => Reference.Keccak.digestBytes (Reference.Keccak.keccak256 x),
    fun x n => (Reference.Keccak.shake256 x n).toList⟩

theorem fast_hash_eq (data : Bytes) :
    leanSphincs.Fast.hashes.keccak256 data = referenceHashes.keccak256 data := by
  simp only [leanSphincs.Fast.hashes, referenceHashes, FastKeccak.keccak256Short_eq,
    FastKeccak.keccak256Array_eq, FastKeccak.keccakF1600_eq, Reference.Keccak.keccak256]
  rfl

private theorem squeeze_migration (pi : KeccakState → Id KeccakState) (n : Nat)
    (s : KeccakState) :
    Reference.Keccak.squeezeWith pi n s = leanSphincs.Keccak.squeezeWith pi n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [Reference.Keccak.squeezeWith, leanSphincs.Keccak.squeezeWith, ih]
    rfl

private theorem shake_migration (pi : KeccakState → Id KeccakState) (data : Bytes) (n : Nat) :
    Reference.Keccak.shake256With pi data n = leanSphincs.Keccak.shake256With pi data n := by
  rw [Reference.Keccak.shake256With_migration]
  simp only [Reference.Keccak.shake256WithOld, leanSphincs.Keccak.shake256With_migration, leanSphincs.Keccak.shake256WithOld,
    absorb_migration, squeeze_migration]
  rfl

theorem runner_hashes_eq : leanSphincs.Fast.hashes = referenceHashes := by
  unfold leanSphincs.Fast.hashes referenceHashes
  have hk := funext fast_hash_eq
  change (fun x => Reference.Keccak.digestBytes (FastKeccak.keccak256Short x)) =
    (fun x => Reference.Keccak.digestBytes (Reference.Keccak.keccak256 x)) at hk
  rw [hk]
  simp only [FastKeccak.keccakF1600_eq, Reference.Keccak.shake256]
  rfl

theorem verify_eq (pk m sig : Bytes) :
    Gen.verify leanSphincs.Fast.hashes pk m sig = Gen.verify referenceHashes pk m sig := by
  rw [runner_hashes_eq]

private theorem reference_hashes_migration :
    referenceHashes =
      ReferenceMigration.adapt
        (leanSphincs.Spec.Forward.hashesOf leanSphincs.Keccak.keccakF1600) := by
  unfold referenceHashes ReferenceMigration.adapt leanSphincs.Spec.Forward.hashesOf
  simp only [Reference.Keccak.shake256, keccak_migration, permutation_migration, shake_migration]
  rfl

theorem reference_verify_migration (pk m sig : Bytes) :
    Gen.verify referenceHashes pk m sig =
      leanSphincs.Spec.Gen.verify
        (leanSphincs.Spec.Forward.hashesOf leanSphincs.Keccak.keccakF1600) pk m sig := by
  rw [reference_hashes_migration]
  apply ReferenceMigration.verify_migration

/-- The measured single-block runner agrees, on arbitrary bytes, with the reviewed oracle spec at Keccak-f. -/
theorem verify_eq_reviewed (pk m sig : Bytes) :
    simulateQ (leanSphincs.Spec.Forward.forwardOnly leanSphincs.Keccak.keccakF1600)
      (leanSphincs.Spec.verify pk m sig) =
    .ok (leanSphincs.Fast.verify pk m sig) := by
  unfold leanSphincs.Fast.verify
  rw [verify_eq, reference_verify_migration]
  exact leanSphincs.Spec.Forward.simulateQ_verify _ _ _ _

end leanSphincs.Implementation
