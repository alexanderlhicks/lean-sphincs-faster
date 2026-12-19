module

public import Proof.Spec.Forward
public import Proof.Spec.ForwardQueries
public import Proof.Fast.Verify
public import Proof.Fast.Signing
public import Proof.Fast.SingleBlock
public import Proof.Fast.Keccak
public import HashSigTools.Proof.Shake

@[expose] public section

open OracleComp

namespace leanSphincs.Implementation

open leanSphincs.Spec

/-! ### Oracle queries -/

theorem keygen_only_forward (seed : Bytes) (height : Nat) :
    AllQueriesSatisfy (Spec.keygen seed height) ForwardQueries.IsForward :=
  ForwardQueries.forward_shape _ _ (ForwardQueries.lifts_keygen seed height)

theorem sign_only_forward (key : SecretKey) (message : Bytes) :
    AllQueriesSatisfy (Spec.sign key message) ForwardQueries.IsForward :=
  ForwardQueries.forward_shape _ _ (ForwardQueries.lifts_sign key message)

theorem verify_only_forward (pk message signature : Bytes) :
    AllQueriesSatisfy (Spec.verify pk message signature) ForwardQueries.IsForward :=
  ForwardQueries.forward_shape _ _ (ForwardQueries.lifts_verify pk message signature)

/-! ### Running the reference with a forward state function -/

theorem simulateQ_keygen (f : KeccakState → KeccakState) (seed : Bytes) (height : Nat) :
    simulateQ (Forward.forwardOnly f) (Spec.keygen seed height) =
      .ok (Id.run (Gen.keygen (Forward.hashesOf f) seed height)) :=
  Forward.lifts_keygen f seed height

theorem simulateQ_sign (f : KeccakState → KeccakState) (key : SecretKey) (message : Bytes) :
    simulateQ (Forward.forwardOnly f) (Spec.sign key message) =
      .ok (Id.run (Gen.sign (Forward.hashesOf f) key message)) :=
  Forward.lifts_sign f key message

theorem simulateQ_verify (f : KeccakState → KeccakState) (pk message signature : Bytes) :
    simulateQ (Forward.forwardOnly f) (Spec.verify pk message signature) =
      .ok (Id.run (Gen.verify (Forward.hashesOf f) pk message signature)) :=
  Forward.lifts_verify f pk message signature

/-! ### The fast runner -/

abbrev referenceHashes := Spec.concreteHashes

theorem fast_hash_eq (data : Bytes) :
    leanSphincs.Fast.hashes.keccak256 data = referenceHashes.keccak256 data := by
  simp only [leanSphincs.Fast.hashes, Fast.digestBytes_eq, referenceHashes, Spec.concreteHashes, FastKeccak.keccak256Short_eq,
    FastKeccak.keccak256Array_eq, FastKeccak.keccakF1600_eq, Keccak.keccak256]
  rfl

theorem runner_hashes_eq : leanSphincs.Fast.hashes = referenceHashes := by
  unfold leanSphincs.Fast.hashes referenceHashes Spec.concreteHashes
  have hk := funext fast_hash_eq
  change (fun x => Fast.digestBytes (FastKeccak.keccak256Short x)) =
    (fun x => Keccak.digestBytes (Keccak.keccak256 x)) at hk
  rw [hk]
  simp only [FastKeccak.shake256_eq, FastKeccak.keccakF1600_eq, Keccak.shake256]
  rfl

theorem verify_eq (pk m sig : Bytes) :
    Fast.verify pk m sig = Id.run (Gen.verify referenceHashes pk m sig) := by
  rw [Fast.verify_with_fast_hashes, runner_hashes_eq]

/-- The concrete reference hashes are the forward interpreter's hashes at Keccak-f[1600]. -/
theorem reference_hashes_eq :
    referenceHashes = Spec.Forward.hashesOf Keccak.keccakF1600 := rfl

theorem keygen_eq_reviewed (seed : Bytes) (height : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed height) =
      .ok (Id.run (Gen.keygen Fast.hashes seed height)) := by
  rw [runner_hashes_eq, reference_hashes_eq]
  exact simulateQ_keygen _ _ _

theorem sign_eq_reviewed (key : SecretKey) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key message) =
      .ok (Id.run (Gen.sign Fast.hashes key message)) := by
  rw [runner_hashes_eq, reference_hashes_eq]
  exact simulateQ_sign _ _ _

/-- Both leaf schedules give the reviewed public key and the full decoded secret key. -/
theorem prepareUsing_eq_reviewed (parallel : Bool) (seed : Bytes) (height : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed height) =
      .ok ((Fast.prepareUsing parallel seed height).map id Fast.PreparedKey.toSecretKey) := by
  rw [Fast.prepareUsing_eq]
  exact keygen_eq_reviewed seed height

/-- The runner's prepared key decodes to the secret key from reviewed key generation. -/
theorem prepare_eq_reviewed (seed : Bytes) (height : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed height) =
      .ok ((Fast.prepare seed height).map id Fast.PreparedKey.toSecretKey) :=
  prepareUsing_eq_reviewed (height ≥ 20) seed height

/-- The runner signs exactly as the reviewed scheme signs with the decoded key. -/
theorem prepared_sign_eq_reviewed (key : Fast.PreparedKey) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key.toSecretKey message) =
      .ok (Fast.signPrepared key message) := by
  rw [Fast.signPrepared_eq]
  exact sign_eq_reviewed key.toSecretKey message

/-- The runner's `--parallel` signer, whose layers and FORS trees run as tasks. -/
theorem parallel_sign_eq_reviewed (key : Fast.PreparedKey) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key.toSecretKey message) =
      .ok (Fast.signParallel key message) := by
  rw [Fast.signParallel_signPrepared]
  exact prepared_sign_eq_reviewed key message

theorem keccak256_eq_reviewed (data : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keccak256 data) =
      .ok (Id.run (Fast.hashes.keccak256 data)) := by
  rw [runner_hashes_eq, reference_hashes_eq]
  exact Forward.lifts_keccak256 _ _

theorem shake256_eq_reviewed (data : Bytes) (size : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.shake256 data size) =
      .ok (Id.run (Fast.hashes.shake256 data size)) := by
  rw [runner_hashes_eq, reference_hashes_eq]
  exact Forward.lifts_shake256 _ _ _

theorem randomizer_eq (key : SecretKey) (message : Bytes) (limit start : Nat) :
    Id.run (Gen.randomizer Fast.hashes key message limit start) =
      Id.run (Gen.randomizer referenceHashes key message limit start) := by
  rw [runner_hashes_eq]

theorem fast_randomizer_eq (key : SecretKey) (message : Bytes) (limit start : Nat) :
    Fast.randomizer key message limit start =
      Id.run (Gen.randomizer referenceHashes key message limit start) := by
  rw [Fast.randomizer_eq]
  exact randomizer_eq key message limit start

theorem wotsCounter_eq (P : Bytes) (layer tree leaf : Nat) (message : Bytes) (limit start : Nat) :
    Fast.wotsCounter P layer tree leaf message limit start =
      Id.run (Gen.wotsCounter referenceHashes P layer tree leaf message limit start) := by
  rw [← runner_hashes_eq]
  exact Fast.wotsCounter_eq P layer tree leaf message limit start

/-- The fast verifier agrees, on arbitrary bytes, with the reviewed oracle spec at Keccak-f. -/
theorem verify_eq_reviewed (pk m sig : Bytes) :
    simulateQ (leanSphincs.Spec.Forward.forwardOnly leanSphincs.Keccak.keccakF1600)
      (leanSphincs.Spec.verify pk m sig) =
    .ok (leanSphincs.Fast.verify pk m sig) := by
  rw [verify_eq, reference_hashes_eq]
  exact simulateQ_verify _ _ _ _

/-- The buffer entry point verifies the exact bytes in the supplied array. -/
theorem verifyBuffer_eq_reviewed (pk m : Bytes) (sig : ByteArray) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Spec.verify pk m sig.data.toList) =
    .ok (Fast.verifyBuffer pk m sig) := by
  rw [Fast.verifyBuffer_eq, runner_hashes_eq, reference_hashes_eq]
  exact simulateQ_verify _ _ _ _

end leanSphincs.Implementation
