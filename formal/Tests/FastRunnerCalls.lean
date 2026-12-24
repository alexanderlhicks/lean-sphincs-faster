import Runner.Fast
import HashSigTools.Runner.CompiledCalls

/-! Check the signature buffer path and the packed permutations in the compiled fast runner. -/

open HashSigTools HashSigTools.Runner

run_cmd CompiledCalls.check ``main [``FastKeccak.permute, ``FastKeccak.wideRounds,
  ``leanSphincs.Runner.Hex.decode, ``leanSphincs.Fast.verifyBuffer] [``Keccak.round, ``leanSphincs.Fast.verify]
