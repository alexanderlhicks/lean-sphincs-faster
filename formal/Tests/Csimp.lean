import Fast.Csimp
import HashSigTools.Runner.CompiledCalls

/-!
Code compiled after importing `Fast.Csimp` runs the fast implementation where it names the
reference at Keccak-f[1600]. `HashSigTools.Runner.CompiledCalls.check` follows the compiled IR.
-/

open leanSphincs leanSphincs.Spec HashSigTools HashSigTools.Runner

def probeGenVerify (pk m sig : Bytes) : Bool := Id.run (Gen.verify concreteHashes pk m sig)
def probeKeygen (seed : Bytes) (height : Nat) : Bytes × SecretKey := F1600.keygen seed height
def probeSign (key : SecretKey) (m : Bytes) : Option Bytes := F1600.sign key m
def probeVerify (pk m sig : Bytes) : Bool := F1600.verify pk m sig
def probeRandomizer (key : SecretKey) (m : Bytes) (limit start : Nat) :
    Option (Bytes × Nat × List Nat) :=
  F1600.randomizer key m limit start
def probeWotsCounter (P : Bytes) (layer tree leaf : Nat) (m : Bytes) (limit start : Nat) :
    Option (Nat × List Nat) :=
  F1600.wotsCounter P layer tree leaf m limit start

run_cmd CompiledCalls.check ``probeGenVerify [``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeKeygen [``Fast.keygen, ``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeSign [``Fast.sign, ``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeVerify [``Fast.verify, ``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeRandomizer [``Fast.randomizer, ``FastKeccak.Eight.eightRounds] [``Keccak.round]
run_cmd CompiledCalls.check ``probeWotsCounter [``Fast.wotsCounter, ``FastKeccak.wideRounds] [``Keccak.round]

-- Compiled in `Scheme.Core.Reference`, before the substitution.
run_cmd CompiledCalls.check ``concreteHashes [``Keccak.round] [``FastKeccak.permute]

/-! Each substitution, stated against the reference expression it replaces. -/

example : concreteHashes = Fast.hashes := concreteHashes_csimp
example : (fun seed height ↦ Id.run (Gen.keygen concreteHashes seed height)) = Fast.keygen :=
  F1600.keygen_csimp
example : (fun key m ↦ Id.run (Gen.sign concreteHashes key m)) = Fast.sign := F1600.sign_csimp
example : (fun pk m sig ↦ Id.run (Gen.verify concreteHashes pk m sig)) = Fast.verify :=
  F1600.verify_csimp
example : (fun key m limit start ↦ Id.run (Gen.randomizer concreteHashes key m limit start)) =
    Fast.randomizer :=
  F1600.randomizer_csimp
example : (fun P layer tree leaf m limit start ↦
      Id.run (Gen.wotsCounter concreteHashes P layer tree leaf m limit start)) = Fast.wotsCounter :=
  F1600.wotsCounter_csimp
