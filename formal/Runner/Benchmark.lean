import Runner.Protocol
import Fast.Verify

open Lean leanSphincs

private structure Case where
  pk : Spec.Bytes
  message : Spec.Bytes
  signature : Spec.Bytes

private def parseCase (line : String) : Except String (Option Case) := do
  let entry ← Json.parse line
  let request ← entry.getObjVal? "request"
  if (← request.getObjValAs? String "op") != "verify" then return none
  if !(← entry.getObjValAs? Bool "expected") then return none
  let field := fun name ↦ request.getObjValAs? String name >>= Runner.fromHex
  return some ⟨← field "pk", ← field "message", ← field "signature"⟩

private def packedSample (initial : FastKeccak.Packed) (count : Nat) : IO (Nat × FastKeccak.Packed) := do
  let mut state := initial
  let start ← IO.monoNanosNow
  for _ in [:count] do
    state := FastKeccak.permute state
  let elapsed := (← IO.monoNanosNow) - start
  return (elapsed, state)

private def packedFloor : IO Nat := do
  let count := 300_000
  let (_, warm) ← packedSample (FastKeccak.pack (Vector.replicate 25 0)) 30_000
  let (first, s₁) ← packedSample warm count
  let (second, s₂) ← packedSample s₁ count
  let (third, s₃) ← packedSample s₂ count
  let elapsed := (max first (min second third)) |> min (max second third)
  IO.println s!"packed Keccak-f: {elapsed / count} ns per permutation, sink {s₃.a00}"
  return elapsed * 829 / count

private def median (current : IO.Ref Case) (verify : Spec.Bytes → Spec.Bytes → Spec.Bytes → Bool)
    (samples : Nat) : IO Nat := do
  let mut times := #[]
  for i in [:samples + 4] do
    let start ← IO.monoNanosNow
    let input ← current.get
    unless verify input.pk input.message input.signature do
      throw (IO.userError "benchmark input rejected")
    let stop ← IO.monoNanosNow
    if i ≥ 4 then times := times.push (stop - start)
  return (times.qsort (· < ·))[samples / 2]?.getD 0

def main (args : List String) : IO Unit := do
  let (file, enforce) ← match args with
    | [file] => pure (file, false)
    | [file, "--check"] => pure (file, true)
    | _ => throw (IO.userError "usage: benchVerify CORPUS [--check]")
  let mut cases := #[]
  for line in ← IO.FS.lines file do
    match parseCase line with
    | .error msg => throw (IO.userError msg)
    | .ok (some input) => cases := cases.push input
    | .ok none => pure ()
  unless !cases.isEmpty do throw (IO.userError "no valid signatures in the corpus")
  let floor ← packedFloor
  let mut worst := 0
  for (input, i) in cases.toList.zipIdx do
    let current ← IO.mkRef input
    let baseline ← median current (fun pk msg sig ↦ Id.run (Spec.Gen.verify Fast.hashes pk msg sig)) 20
    let fast ← median current Fast.verify 20
    IO.println s!"valid case {i}: single-block {baseline / 1000} μs, fast {fast / 1000} μs"
    worst := max worst fast
  IO.println s!"packed floor {floor / 1000} μs, 2× target {2 * floor / 1000} μs, slowest median {worst / 1000} μs"
  if enforce && worst > 2 * floor then
    throw (IO.userError "verification exceeded twice the packed permutation floor")
