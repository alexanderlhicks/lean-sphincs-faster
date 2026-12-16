module

public import Scheme.Core.Reference

@[expose] public section

namespace leanSphincs.Fast

/-- Schedule consecutive ranges together and collect results in input order. -/
def parallelChunks {α β : Type} (f : List α → List β) (inputs : List α)
    (batchSize : Nat) : List β :=
  let tasks := (Spec.chunks inputs batchSize).map fun chunk ↦ Task.spawn fun _ ↦ f chunk
  (tasks.map Task.get).flatten

def parallelMap {α β : Type} (f : α → β) (inputs : List α) (batchSize : Nat) : List β :=
  parallelChunks (List.map f) inputs batchSize

end leanSphincs.Fast
