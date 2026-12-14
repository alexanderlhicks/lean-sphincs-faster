import Runner.Reference
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`Init, `Lean, `Std, `Scheme.Core, `Runner.Protocol, `Runner.Reference]
  for h : i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    unless allowed.any (·.isPrefixOf name) do
      throwError "reference executable imports {name}"
    unless [`Init, `Lean, `Std].any (·.isPrefixOf name) do
      for decl in env.header.moduleData[i]!.constNames do
        if Compiler.hasCSimpAttribute env decl then
          throwError "reference executable imports compiler substitution {decl} from {name}"
