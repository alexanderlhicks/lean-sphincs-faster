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

/-- Start every job as a task, then wait for each in order. -/
def runParallel {α : Type} (jobs : List (Unit → α)) : List α :=
  let tasks := jobs.map fun job ↦ Task.spawn job
  tasks.map Task.get

/-- Busy work of about 0.2 ms, for `startWorkers`. -/
def spinWork (seed : Nat) : Nat := Id.run do
  let mut x : UInt64 := seed.toUInt64
  for _ in [:50000] do x := x * 6364136223846793005 + 1442695040888963407
  return x.toNat

/-- Lean's task manager starts a pool worker only when it counts no idle one, so a burst of
tasks queued while a single worker is idle runs on that worker, one task after another. Queue
`n` short jobs at once, before any can finish, so that the pool holds up to `n` workers (it
stops at the number of cores) for later bursts. -/
def startWorkers (n : Nat) : IO Unit := do
  let started := runParallel ((List.range n).map fun j _ ↦ spinWork j)
  if started.length ≠ n then throw (IO.userError "task pool did not start")

end leanSphincs.Fast
