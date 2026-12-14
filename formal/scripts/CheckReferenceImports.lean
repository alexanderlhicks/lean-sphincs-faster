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
    let data := env.header.moduleData[i]!
    if (`Scheme.Core).isPrefixOf name then
      for dependency in data.imports do
        unless [`Init, `Scheme.Core].any (·.isPrefixOf dependency.module) do
          throwError "reference core module {name} imports {dependency.module}"
    unless [`Init, `Lean, `Std].any (·.isPrefixOf name) do
      for decl in data.constNames do
        if isExtern env decl || (Compiler.getImplementedBy? env decl).isSome then
          throwError "reference executable overrides {decl} in {name}"
        if Compiler.hasCSimpAttribute env decl then
          throwError "reference executable imports compiler substitution {decl} from {name}"
