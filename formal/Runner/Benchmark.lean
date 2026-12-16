import Runner.Protocol
import Fast.Verify

open Lean leanSphincs leanSphincs.Spec leanSphincs.Fast FastKeccak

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

private def scalarBaseline : IO Nat := do
  let count := 300_000
  let (_, warm) ← packedSample (FastKeccak.pack (Vector.replicate 25 0)) 30_000
  let (first, s₁) ← packedSample warm count
  let (second, s₂) ← packedSample s₁ count
  let (third, s₃) ← packedSample s₂ count
  let elapsed := (max first (min second third)) |> min (max second third)
  IO.println s!"packed Keccak-f: {elapsed / count} ns per permutation, sink {s₃.a00}"
  return elapsed * 829 / count

private def chainSample (template : FastKeccak.Packed) (initial : Fast.Node) (count : Nat) :
    IO (Nat × Fast.Node) := do
  let mut node := initial
  let start ← IO.monoNanosNow
  for i in [:count] do
    node := Fast.chainStep template node (i % Spec.W)
  return ((← IO.monoNanosNow) - start, node)

private def chainBaseline : IO Nat := do
  let count := 300_000
  let headerBytes := List.replicate 36 42
  let template := FastKeccak.singleInit headerBytes.toArray
  let (_, warm) ← chainSample template ⟨7, 11, 42⟩ 30_000
  let (first, s₁) ← chainSample template warm count
  let (second, s₂) ← chainSample template s₁ count
  let (third, s₃) ← chainSample template s₂ count
  let elapsed := (max first (min second third)) |> min (max second third)
  IO.println s!"WOTS chainStep: {elapsed / count} ns per step, sink {s₃.lo}"
  return elapsed / count

/-- Time the same recovery routines used by the verifier, with clocks at phase boundaries. -/
private def samplePhases (input : Case) : IO (Array Nat) := do
  let t0 ← IO.monoNanosNow
  unless input.signature.length = SIG do throw (IO.userError "bad signature size")
  let sig := Span.ofBytes input.signature
  let P := input.pk.take N
  let root := input.pk.drop N
  let t1 ← IO.monoNanosNow
  let (index, indices) := Id.run (Gen.digest hashes (sig.take N).toBytes P root input.message)
  let (tree, leaf) := position index 0
  let t2 ← IO.monoNanosNow
  let mut node := ViewVerify.forsRoot P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
  let t3 ← IO.monoNanosNow
  let mut rest := sig.drop (N + K * (A + 1) * N)
  let mut wots := 0
  let mut climb := 0
  for layer in [:3] do
    let time ← IO.monoNanosNow
    let (tree, leaf) := position index layer
    let some pk := ViewVerify.wotsRoot P layer tree leaf node (rest.take (4 + V * N)) |
      throw (IO.userError "benchmark signature rejected at WOTS")
    let middle ← IO.monoNanosNow
    let header := singleInit (treePrefix P layer tree TREE 0).toArray
    let afterWots := rest.drop (4 + V * N)
    let height := LAYERS.getD layer 0
    node := ViewVerify.climb header (fun _ i ↦ i) leaf pk ((afterWots.take (height*N)).chunks N)
    rest := afterWots.drop (height*N)
    let stop ← IO.monoNanosNow
    wots := wots + (middle - time)
    climb := climb + (stop - middle)
  let t4 ← IO.monoNanosNow
  unless ViewVerify.rootMatches node root do throw (IO.userError "bad observed root")
  let t5 ← IO.monoNanosNow
  return #[t1-t0, t2-t1, t3-t2, wots, climb, t5-t4]

private def phaseMedians (current : IO.Ref Case) : IO (Array Nat) := do
  let mut samples := #[]
  for j in [:56] do
    let result ← samplePhases (← current.get)
    if j ≥ 6 then samples := samples.push result
  return (List.range 6).toArray.map fun phase ↦
    ((samples.map (·[phase]!)).qsort (· < ·))[25]! / 1000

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
  let baseline ← scalarBaseline
  let _ ← chainBaseline
  let mut worst := 0
  for (input, i) in cases.toList.zipIdx do
    let current ← IO.mkRef input
    let singleBlock ← median current (fun pk msg sig ↦ Id.run (Spec.Gen.verify Fast.hashes pk msg sig)) 60
    let fast ← median current Fast.verify 60
    IO.println s!"valid case {i}: single-block {singleBlock / 1000} μs, fast {fast / 1000} μs"
    IO.println s!"  difference from scalar baseline: {(fast.toFloat - baseline.toFloat) / 1000000} ms"
    let stages ← phaseMedians current
    IO.println s!"  phase medians (μs): buffer {stages[0]!}, digest {stages[1]!}, FORS {stages[2]!}, WOTS {stages[3]!}, climbs {stages[4]!}, root {stages[5]!}"
    worst := max worst fast
  IO.println s!"scalar baseline {baseline / 1000} μs, 3× target {3 * baseline / 1000} μs, slowest median {worst / 1000} μs"
  if enforce && worst > 3 * baseline then
    throw (IO.userError "verification exceeded three times the scalar baseline")
