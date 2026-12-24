import Runner.Fast.Hex
import Runner.Protocol
import Fast.Verify
import Fast.Signing

open leanSphincs

def main (args : List String) : IO Unit := do
  let (prepare, sign) ← match args with
    | [] => pure (Fast.prepare, Fast.signPrepared)
    | ["--parallel"] => do
      Fast.startWorkers 64
      pure (Fast.prepareUsing true, Fast.signParallel)
    | _ => throw (IO.userError "usage: fast [--parallel]")
  Runner.run ⟨Fast.hashes, Runner.Hex.fromHexBuffer, Fast.verifyBuffer, prepare, sign,
    Fast.randomizer, Fast.wotsCounter, none⟩
