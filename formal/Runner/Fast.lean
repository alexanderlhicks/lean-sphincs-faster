import Runner.Protocol
import Fast.Verify
import Fast.Signing

open leanSphincs

def main : IO Unit :=
  Runner.run ⟨Fast.hashes, Fast.verify, Fast.prepare, Fast.signPrepared, Fast.randomizer, Fast.wotsCounter, none⟩
