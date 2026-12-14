import Runner.Fast
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`Init, `Lean, `Std, `Scheme.Core, `Fast, `Runner.Protocol, `Runner.Fast]
  for h : i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    unless allowed.any (·.isPrefixOf name) do
      throwError "fast executable imports {name}"
    unless [`Init, `Lean, `Std].any (·.isPrefixOf name) do
      for decl in env.header.moduleData[i]!.constNames do
        if isExtern env decl || (Compiler.getImplementedBy? env decl).isSome then
          throwError "fast executable overrides {decl} in {name}"
