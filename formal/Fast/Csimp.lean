module

public import HashSigTools.Fast.Csimp
public import Statements.Implementation

/-!
# Opt-in compiler substitution of the reference by the fast implementation

Importing this module makes Lean's compiler run the fast implementation wherever code compiled
afterwards names the reference at Keccak-f[1600]. Each `@[csimp]` theorem is a proved equality,
for every input, so results are unchanged. See [README.md](README.md).

- `Spec.concreteHashes`, the reference's Keccak-256 and SHAKE256, becomes `Fast.hashes`. Code
  that passes `Spec.concreteHashes` to the readable `Spec.Gen` functions keeps their structure
  and runs the fast hashes.
- `Spec.F1600.keygen`, `sign`, `verify`, `randomizer` and `wotsCounter` are the reference functions at
  Keccak-f[1600], as the reference runner computes them. Each becomes the corresponding fast
  function.
- `HashSigTools.Fast.Csimp` substitutes the shared readable Keccak functions.

Code compiled before the import, including the reference runner, is unchanged. Neither runner
may import this module.
-/

@[expose] public section

namespace leanSphincs.Spec

open Implementation

@[csimp] theorem concreteHashes_csimp : @concreteHashes = @Fast.hashes :=
  runner_hashes_eq.symm

namespace F1600

def keygen (seed : Bytes) (height : Nat) : Bytes × SecretKey :=
  Id.run (Gen.keygen concreteHashes seed height)

def sign (key : SecretKey) (message : Bytes) : Option Bytes :=
  Id.run (Gen.sign concreteHashes key message)

def verify (pk message signature : Bytes) : Bool :=
  Id.run (Gen.verify concreteHashes pk message signature)

def randomizer (key : SecretKey) (message : Bytes) (limit start : Nat) :
    Option (Bytes × Nat × List Nat) :=
  Id.run (Gen.randomizer concreteHashes key message limit start)

def wotsCounter (P : Bytes) (layer tree leaf : Nat) (message : Bytes) (limit start : Nat) :
    Option (Nat × List Nat) :=
  Id.run (Gen.wotsCounter concreteHashes P layer tree leaf message limit start)

@[csimp] theorem keygen_csimp : @keygen = @Fast.keygen := by
  funext seed height
  rw [keygen, Fast.keygen, Fast.prepare_eq, runner_hashes_eq]

@[csimp] theorem sign_csimp : @sign = @Fast.sign := by
  funext key message
  rw [sign, Fast.sign, Fast.signPrepared_eq, Fast.PreparedKey.toSecretKey_ofSecretKey,
    runner_hashes_eq]

@[csimp] theorem verify_csimp : @verify = @Fast.verify := by
  funext pk message signature
  exact (Implementation.verify_eq pk message signature).symm

@[csimp] theorem randomizer_csimp : @randomizer = @Fast.randomizer := by
  funext key message limit start
  exact (Implementation.fast_randomizer_eq key message limit start).symm

@[csimp] theorem wotsCounter_csimp : @wotsCounter = @Fast.wotsCounter := by
  funext P layer tree leaf message limit start
  exact (Implementation.wotsCounter_eq P layer tree leaf message limit start).symm

end F1600

end leanSphincs.Spec
