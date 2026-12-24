import Runner.Reference.Trace

open leanSphincs

def main : IO Unit :=
  Runner.run ⟨Spec.concreteHashes, Runner.fromHex,
    fun pk msg sig ↦ Id.run (Spec.Gen.verify Spec.concreteHashes pk msg sig),
    fun seed height ↦ Id.run (Spec.Gen.keygen Spec.concreteHashes seed height),
    fun key msg ↦ Id.run (Spec.Gen.sign Spec.concreteHashes key msg),
    fun sk msg limit start ↦ Id.run (Spec.Gen.randomizer Spec.concreteHashes sk msg limit start),
    fun P layer tree leaf msg limit start ↦
      Id.run (Spec.Gen.wotsCounter Spec.concreteHashes P layer tree leaf msg limit start),
    some Runner.Reference.verifyTrace⟩
