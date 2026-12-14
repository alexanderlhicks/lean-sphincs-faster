import Runner.Protocol

open leanSphincs

def main : IO Unit :=
  Runner.run ⟨Reference.concreteHashes, fun pk msg sig ↦
    Id.run (Reference.Gen.verify Reference.concreteHashes pk msg sig)⟩
