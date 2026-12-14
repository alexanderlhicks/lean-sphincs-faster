import Runner.Protocol

open leanSphincs

def main : IO Unit :=
  Runner.run ⟨Spec.concreteHashes,
    fun pk msg sig ↦ Id.run (Spec.Gen.verify Spec.concreteHashes pk msg sig),
    fun seed height ↦ Id.run (Spec.Gen.keygen Spec.concreteHashes seed height),
    fun key msg ↦ Id.run (Spec.Gen.sign Spec.concreteHashes key msg)⟩
