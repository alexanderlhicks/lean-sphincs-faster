module

public import Fast.Parallel

@[expose] public section

namespace leanSphincs.Fast

private theorem chunks_flatten {α : Type} (inputs : List α) (width : Nat) :
    (Spec.chunks inputs width).flatten = inputs := by
  cases inputs with
  | nil => simp [Spec.chunks]
  | cons x rest =>
    cases width with
    | zero => simp [Spec.chunks]
    | succ width =>
      rw [Spec.chunks, List.flatten_cons, chunks_flatten (rest.drop width) (width + 1)]
      simp
termination_by inputs.length
decreasing_by simp; omega

theorem parallelMap_eq {α β : Type} (f : α → β) (inputs : List α) (batchSize : Nat) :
    parallelMap f inputs batchSize = inputs.map f := by
  unfold parallelMap parallelChunks
  dsimp only
  rw [List.map_map]
  change ((Spec.chunks inputs batchSize).map (List.map f)).flatten = inputs.map f
  rw [← List.map_flatten, chunks_flatten]

theorem runParallel_eq {α : Type} (jobs : List (Unit → α)) :
    runParallel jobs = jobs.map (· ()) := by
  unfold runParallel
  rw [List.map_map]
  rfl

end leanSphincs.Fast
