import Runner.Protocol
import Fast.Verify

open leanSphincs

def main : IO Unit :=
  Runner.run ⟨Fast.hashes, Fast.verify⟩
