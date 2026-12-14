module

public import Scheme.Core.Reference
public import Scheme.Shake
public import Model.SignatureScheme

@[expose] public section

/-! The oracle instances of the algorithms in `Scheme/Core/Reference.lean`. -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model

/-- A computation that calls the permutation. -/
abbrev Perm := OracleComp RandomPermutationOracles

/-- Keccak-256 over `π`. -/
def keccak256 (data : Bytes) : Perm Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With queryPermutation data

/-- SHAKE256 over `π`, read to `length` bytes. -/
def shake256 (data : Bytes) (length : ℕ) : Perm Bytes :=
  Vector.toList <$> Keccak.shake256With queryPermutation data length

def oracleHashes : Hashes Perm := ⟨keccak256, shake256⟩

abbrev th := @Gen.th Perm _ oracleHashes
abbrev secrets := @Gen.secrets Perm _ oracleHashes
abbrev merkle := @Gen.merkle Perm _
abbrev climb := @Gen.climb Perm _
abbrev chain := @Gen.chain Perm _ oracleHashes
abbrev digits := @Gen.digits Perm _ oracleHashes
abbrev wotsSecrets := @Gen.wotsSecrets Perm _ oracleHashes
abbrev wotsPk := @Gen.wotsPk Perm _ oracleHashes
abbrev wotsCounter := @Gen.wotsCounter Perm _ oracleHashes
abbrev wotsSign := @Gen.wotsSign Perm _ oracleHashes
abbrev wotsPkFromSig := @Gen.wotsPkFromSig Perm _ oracleHashes
abbrev treeNode := @Gen.treeNode Perm _ oracleHashes
abbrev forsNode := @Gen.forsNode Perm _ oracleHashes
abbrev forsSign := @Gen.forsSign Perm _ oracleHashes
abbrev forsPkFromSig := @Gen.forsPkFromSig Perm _ oracleHashes
abbrev digest := @Gen.digest Perm _ oracleHashes
abbrev keygen := @Gen.keygen Perm _ oracleHashes
abbrev randomizer := @Gen.randomizer Perm _ oracleHashes
abbrev signLayer := @Gen.signLayer Perm _ oracleHashes
abbrev sign := @Gen.sign Perm _ oracleHashes
abbrev verifyLayer := @Gen.verifyLayer Perm _ oracleHashes
abbrev verify := @Gen.verify Perm _ oracleHashes

/-! ### The scheme in the model -/

/-- leanSPHINCS with a pruning profile: a uniform 32-byte seed, messages of `MSG_LEN` bytes, and
signatures as bytes. -/
noncomputable def scheme (profile : Profile) :
    SignatureScheme (Vector UInt8 32) Bytes SecretKey (Vector UInt8 MSG_LEN) Bytes where
  sampleSeed := $ᵗ Vector UInt8 32
  generateKeys seed := keygen seed.toList profile.b
  sign secretKey message := sign secretKey message.toList
  verify publicKey message signature := verify publicKey message.toList signature

end leanSphincs.Spec
