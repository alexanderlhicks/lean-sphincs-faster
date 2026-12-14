module

public import Scheme.Core.Reference

@[expose] public section

namespace leanSphincs.Fast

/-- Schedule consecutive ranges together and collect results in input order. -/
def parallelMap {α β : Type} (f : α → β) (inputs : List α) (batchSize : Nat) : List β :=
  let tasks := (Spec.chunks inputs batchSize).map fun chunk ↦ Task.spawn fun _ ↦ chunk.map f
  (tasks.map Task.get).flatten

end leanSphincs.Fast
