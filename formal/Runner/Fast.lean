import Runner.Protocol
import Fast.Verify
import Fast.Signing

open leanSphincs

def main (args : List String) : IO Unit := do
  let prepare ← match args with
    | [] => pure Fast.prepare
    | ["--parallel"] => pure (Fast.prepareUsing true)
    | _ => throw (IO.userError "usage: fast [--parallel]")
  Runner.run ⟨Fast.hashes, Fast.verify, prepare, Fast.signPrepared, Fast.randomizer, Fast.wotsCounter, none⟩
