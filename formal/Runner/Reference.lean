import Runner.Protocol

open leanSphincs

def main : IO Unit :=
  Runner.run ⟨Spec.concreteHashes, fun pk msg sig ↦
    Id.run (Spec.Gen.verify Spec.concreteHashes pk msg sig)⟩
