import Runner.Protocol
import Fast.Verify
import Fast.Signing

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
  -- A verification makes 920 permutations (`VERIFY` in scripts/scheme.py).
  return elapsed * 920 / count

private def chainSample (template : FastKeccak.Packed) (initial : Fast.Node) (count : Nat) :
    IO (Nat × Fast.Node) := do
  let mut node := initial
  let start ← IO.monoNanosNow
  for i in [:count] do
    node := Fast.chainStep template node (i % Spec.W)
  return ((← IO.monoNanosNow) - start, node)

private def chainBaseline : IO Nat := do
  let count := 300_000
  let headerBytes := List.replicate 38 42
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
  let buffer := Fast.signatureBuffer input.signature
  unless buffer.size = SIG do throw (IO.userError "bad signature size")
  let sig : Span := ⟨buffer, 0, buffer.size, by simp⟩
  let P := input.pk.take N
  let root := input.pk.drop N
  let t1 ← IO.monoNanosNow
  let (index, indices) := Fast.digest (sig.take N).toBytes P root input.message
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
    let header := verifyHeader P layer tree TREE 0
    let afterWots := rest.drop (4 + V * N)
    let height := LAYERS.getD layer 0
    node := ViewVerify.climbPath header 0 leaf pk (afterWots.take (height*N))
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

private def timeLeaves (derive : List Nat → List Fast.Node) (indices : List Nat) :
    IO (List Fast.Node × Nat) := do
  let start ← IO.monoNanosNow
  let leaves := derive indices
  return (leaves, (← IO.monoNanosNow) - start)

/-- Seed lengths around the SHAKE256 rate of 136 bytes, for the input `P ++ address ++ S` with an
`N`-byte public seed and a 22-byte address: at the middle length the input fills one block exactly. -/
private def rateSeeds : List Nat := [135, 136, 137].map (· - (N + 22))

/-- Compare whole ordered lists, including irregular chunk boundaries,
partial batches and SHAKE inputs just below, at and above the rate. -/
private def benchLeaves : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  let check := fun (xs ys : List Fast.Node) ↦ do
    unless xs.map Fast.writeNode == ys.map Fast.writeNode do
      throw (IO.userError "WOTS leaf mismatch")
  let checkPaths := fun p s layer tree (indices : List Nat) ↦ do
    let expected := indices.map (Fast.wotsPkNode p s layer tree)
    let generate := Fast.LeafBatch.generateTree p s layer tree
    check expected (generate indices)
    check expected (Fast.parallelChunks generate indices 9)
  for n in [:17] do
    checkPaths P S 2 0 (List.range' (2 ^ 20 - n) n)
  for size in rateSeeds do
    checkPaths P (List.replicate size 1) 1 257 (List.range' 3 13)
  checkPaths (P.drop 1) S 0 65537 (List.range 8)
  checkPaths P S 0 65537 [31, 1, 0, 7, 7, 4, 17, 15, 5]
  checkPaths P S 1 (2 ^ 32 - 1) [0, 255, 256, 65535, 65536, 16777215, 16777216, 2 ^ 32 - 1]
  let single := List.map (Fast.wotsPkNode P S 2 0)
  let batch := Fast.LeafBatch.generate P S 2 0
  let prepared := Fast.LeafBatch.generateTree P S 2 0
  let mut singles := #[]
  let mut batches := #[]
  let mut packed := #[]
  for i in [:101] do
    let indices := List.range' (i * 32) 32
    let first := i % 2 == 0
    let (ref, v) ← timeLeaves single indices
    let (a, t) ← timeLeaves (if first then batch else prepared) indices
    let (b, u) ← timeLeaves (if first then prepared else batch) indices
    check ref a
    check ref b
    if i > 0 then
      singles := singles.push v
      batches := batches.push (if first then t else u)
      packed := packed.push (if first then u else t)
  let us := fun (xs : Array Nat) ↦ (xs.qsort (· < ·))[xs.size / 2]!.toFloat / 1000
  IO.println s!"32 WOTS leaves: individual {us singles} µs, eight {us batches} µs, prepared {us packed} µs"

/-- Compare every unpacked secret with the continuous lane reader. Include
partial batches and mixed input lengths across the SHAKE rate boundary. -/
private def checkForsStreams : IO Unit := do
  let input := fun c : Nat ↦ List.replicate (135 + c % 3) c.toUInt8
  let entries := (List.range' 3 19).map fun c ↦ (c * 67, c)
  let streams := Fast.Fors.derive input entries
  unless streams.map Prod.fst == entries do throw (IO.userError "FORS tree order changed")
  for ((_, c), groups) in streams do
    let count := 2 ^ A / 4
    let expected := ShakeChains.consume (fun _ ↦ id) 0 count (ShakeChains.lanes (input c) count)
    let actual := groups.foldr Chain8.prepend []
    unless actual.map Fast.writeNode == expected.map Fast.writeNode do
      throw (IO.userError s!"FORS secret mismatch in tree {c}")
    for s in [0, 3, 4, 67, 68, 1019, 1020, 1023, 1024] do
      unless Fast.Fors.secret groups s == ((expected[s]?).map Fast.writeNode).getD [] do
        throw (IO.userError s!"FORS secret selection mismatch at {s}")

/-- Precompute one full tree and check every sibling choice against it. -/
private def checkForsPaths (P S : Spec.Bytes) : IO Unit := do
  let c := 13
  let header := singleInit (treePrefix P 0 257 FORS_TREE 31).toArray
  let input := P ++ adrs 0 257 FORS_PRF 31 0 (c * 2 ^ A) ++ S
  let groups := Fors.single 15 (Fors.initial input)
  let leaves := Fors.leaves (withHeight header 0) (c * 2 ^ A) 0 groups
  let levels := merkleNodes (forsParentLevel header c) A leaves.toArray
  for s in [:2 ^ A + 1] do
    let path := (List.range A).map fun z ↦ nodeAt levels z ((s / 2 ^ z).xor 1)
    let expected := (nodeAt levels A 0, Fors.secret groups s ++ path.flatten)
    unless forsSigningOpening c s header groups == expected do
      throw (IO.userError s!"FORS opening mismatch at leaf {s}")

/-- Previous signer with all streams, leaves and Merkle levels materialized. -/
private def fullFors (P S : Spec.Bytes) (indices : List Nat) (tree : Nat) : Spec.Bytes × Spec.Bytes :=
  let header := singleInit (treePrefix P 0 tree FORS_TREE 31).toArray
  let input := fun c ↦ P ++ adrs 0 tree FORS_PRF 31 0 (c * 2 ^ A) ++ S
  let (roots, sig) := (Fors.derive input indices.zipIdx).foldl (fun (roots, sig) ((s, c), groups) ↦
    let leaves := Fors.leaves (withHeight header 0) (c * 2 ^ A) 0 groups
    let (root, path) := Fors.opening (forsParentLevel header c) (fun z ↦ (s / 2 ^ z).xor 1)
      A leaves.toArray
    (roots ++ root, sig ++ (Fors.secret groups s ++ path))) (([] : Spec.Bytes), ([] : Spec.Bytes))
  (writeNode (hashNode (P ++ adrs 0 tree FORS_ROOTS 31 ++ roots)), sig)

private def timeOpening (f : Nat → Spec.Bytes × Spec.Bytes) (tree : Nat) :
    IO ((Spec.Bytes × Spec.Bytes) × Nat × Nat) := do
  let before ← IO.getNumHeartbeats
  let start ← IO.monoNanosNow
  let result := f tree
  let elapsed := (← IO.monoNanosNow) - start
  return (result, elapsed, (← IO.getNumHeartbeats) - before)

/-- Compare every lower-tree opening against the complete Merkle levels,
varying both the tree address and layer. -/
private def benchTrees : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  for size in 32 :: rateSeeds do
    let seed := List.replicate size (1 : UInt8)
    let start := 2 ^ 32 - 8
    let src := Fast.LeafBatch.treeSource P seed 1 257 start
    let batch := (FastKeccak.Tree8.next src).1
    let expected := Fast.LeafBatch.run8 P seed 1 257 (FastKeccak.Tree8.indices start)
    let encode := fun b ↦ (FastKeccak.Tree8.prepend b []).map Fast.writeNode
    unless encode batch == encode expected do
      throw (IO.userError s!"WOTS input mismatch at seed length {size}")
  let mut oldTimes := #[]
  let mut newTimes := #[]
  for i in [:129] do
    let tree := i + 257
    let leaf := i / 2 % 32
    let layer := i % 2
    let full := fun j ↦
      let leaves := LeafBatch.generate P S layer tree (List.range 32)
      let levels := merkleNodes (treeParentLevel P layer tree) 5 leaves.toArray
      let path := (List.range 5).map fun z ↦ nodeAt levels z ((j / 2 ^ z).xor 1)
      (nodeAt levels 5 0, path.flatten)
    let fused := wotsOpening P S layer tree
    let first := (i / 64) % 2 == i % 2
    let (a, t, x) ← timeOpening (if first then full else fused) leaf
    let (b, u, y) ← timeOpening (if first then fused else full) leaf
    unless a == b && a.1.length == N && a.2.length == 5*N do
      throw (IO.userError s!"WOTS tree mismatch in layer {layer}, leaf {leaf}")
    if i == 0 then
      IO.println s!"Lower tree heartbeats: full {x}, fused {y}"
    else
      oldTimes := oldTimes.push (if first then t else u)
      newTimes := newTimes.push (if first then u else t)
  let us := fun (xs : Array Nat) ↦ (xs.qsort (· < ·))[xs.size / 2]!.toFloat / 1000
  IO.println s!"Lower WOTS tree (µs): full {us oldTimes}, fused {us newTimes}"

/-- Include unaligned nodes and short spans with nonzero bytes just beyond
the view. A wide load must respect the span boundary. -/
private def checkNodeReads : IO Unit := do
  let bytes := Span.ofBytes ((List.range (3 * N)).map fun i ↦ (i + 1).toUInt8)
  for start in [:N] do
    for size in [:N + 2] do
      let view := (bytes.drop start).take size
      unless writeNode view.node == writeNode (readNode view.toBytes) do
        throw (IO.userError s!"node mismatch at offset {start}, length {size}")

/-- Check each remainder of the unrolled copy loop, including oversized
inputs whose suffix must never turn them into a valid-length signature. -/
private def checkSignatureBuffer : IO Unit := do
  let bytes := (List.range (2 * SIG)).map fun i ↦ (i * 43 + 17).toUInt8
  let sizes := List.range 9 ++ List.range' (SIG - 16) 33 ++ [2 * SIG]
  for size in sizes do
    let xs := bytes.take size
    let buf := Fast.signatureBuffer xs
    unless buf.size ≤ SIG + 8 && buf.data.toList == xs.take buf.size &&
        (if size ≤ SIG then buf.size == size else buf.size > SIG) do
      throw (IO.userError s!"signature copy mismatch at length {size}")

private def benchFors : IO Unit := do
  checkSignatureBuffer
  checkNodeReads
  checkForsStreams
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  let indices := [0, 1, 2, 3, 4, 7, 8, 67, 68, 69, 511, 512, 1019, 1020, 1021, 1022, 1023]
  for xs in [indices, [1024, 0, 0]] do
    unless Fast.forsSign P S 257 31 xs == Id.run (Gen.forsSign Fast.hashes P S 257 31 xs) do
      throw (IO.userError "FORS root or opening mismatch")
  checkForsPaths P S
  let full := fullFors P S indices
  let fused := fun tree ↦ Fast.forsSign P S tree 31 indices
  let mut fullTimes := #[]
  let mut fusedTimes := #[]
  for i in [:41] do
    let first := i % 2 == 0
    let (a, t, x) ← timeOpening (if first then full else fused) (257 + i)
    let (b, u, y) ← timeOpening (if first then fused else full) (257 + i)
    unless a == b && a.1.length == N && a.2.length == K * (A + 1) * N do
      throw (IO.userError s!"FORS mismatch at sample {i}")
    let sig := Span.ofBytes a.2
    unless writeNode (ViewVerify.forsRoot P (257 + i) 31 indices sig) == a.1 do
      throw (IO.userError s!"FORS recovery mismatch at sample {i}")
    if i == 0 then
      let header := singleInit (treePrefix P 0 257 FORS_TREE 31).toArray
      let openings := (indices.zip (sig.chunks ((A + 1) * N))).zipIdx
      for n in [:K + 1] do
        let xs := openings.take n
        let roots := ViewVerify.openingRoots header xs
        unless roots.map writeNode == (xs.map (ViewVerify.openingRoot header)).map writeNode do
          throw (IO.userError s!"FORS batch mismatch with {n} openings")
    if i == 0 then
      IO.println s!"FORS heartbeats ({K} trees): full {x}, fused {y}"
    else
      fullTimes := fullTimes.push (if first then t else u)
      fusedTimes := fusedTimes.push (if first then u else t)
  let ms := fun (xs : Array Nat) ↦ (xs.qsort (· < ·))[xs.size / 2]!.toFloat / 1000000
  IO.println s!"FORS signing ({K} trees): full {ms fullTimes} ms, fused {ms fusedTimes} ms"

private def timeSearch (search : Nat → Fast.Search.Result) (start : Nat) :
    IO (Fast.Search.Result × Nat) := do
  let t ← IO.monoNanosNow
  let result := search start
  return (result, (← IO.monoNanosNow) - t)

/-- Use the same starting randomizers as standard-profile signing. Alternate
the old and new searches and compare the entire result outside the timers. -/
private def benchRandomizer : IO Unit := do
  let (_, key) := Fast.prepare (List.replicate 32 0) Profile.standard.b
  let sk := key.seedKey
  let mut oldTimes := #[]
  let mut newTimes := #[]
  let mut attempts := 0
  for i in [:97] do
    let m := (if i == 0 then 255 else i - 1).toUInt8 :: (List.range' 1 (MSG_LEN - 1)).map Nat.toUInt8
    let o := Id.run (Fast.hashes.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m))
    let start := Spec.toNat (o.take N)
    let old := fun r ↦ Id.run (Gen.randomizer Fast.hashes sk m ATTEMPTS r)
    let fast := Fast.randomizer sk m ATTEMPTS
    let first := i % 2 == 0
    let (a, t) ← timeSearch (if first then old else fast) start
    let (b, u) ← timeSearch (if first then fast else old) start
    unless a == b do throw (IO.userError s!"randomizer mismatch at sample {i}")
    let some (R, _, _) := a | throw (IO.userError "randomizer budget exhausted")
    if i > 0 then
      attempts := attempts + (Spec.toNat R + 2 ^ (8 * N) - start) % 2 ^ (8 * N) + 1
      oldTimes := oldTimes.push (if first then t else u)
      newTimes := newTimes.push (if first then u else t)
  let us := fun (xs : Array Nat) ↦ (xs.qsort (· < ·))[xs.size / 2]!.toFloat / 1000
  IO.println s!"Randomizer ({attempts} trials over 96 messages): scalar {us oldTimes} µs, batched {us newTimes} µs"

/-- Original scalar signing path, including SHAKE output and serialization. -/
private def scalarValues (P S : Spec.Bytes) (ds : List Nat) : Spec.Bytes :=
  let starts := Id.run (Gen.wotsSecrets Fast.hashes P S 0 257 31)
  let header := Fast.chainHeader P 0 257 31
  let values := starts.zipIdx.map fun (x, j) ↦
    Fast.chainWith header P 0 257 31 j x 0 (ds.getD j 0)
  values.flatten

private def timeValues (f : List Nat → Spec.Bytes) (ds : List Nat) : IO (Spec.Bytes × Nat) := do
  let t ← IO.monoNanosNow
  let values := f ds
  return (values, (← IO.monoNanosNow) - t)

private def benchWots : IO Unit := do
  let S := List.replicate 32 0
  let (_, key) := Fast.prepare S Profile.standard.b
  let P := key.P
  let check := fun p s ds ↦ do
    unless scalarValues p s ds == Fast.wotsValues p s 0 257 31 ds do
      throw (IO.userError "WOTS endpoint mismatch")
  let mixed := (List.range V).map fun i ↦ (i * 13) % W
  for ds in [[], [15, 0, 7], List.replicate V 0, List.replicate V 15,
             mixed, mixed.reverse, mixed ++ [5, 6]] do
    check P S ds
  check (P.drop 1) S mixed
  for n in rateSeeds do check P (List.replicate n 1) mixed
  let mut search := #[]
  let mut scalar := #[]
  let mut packed := #[]
  let mut trials := 0
  for i in [:97] do
    let m := be N i
    let t0 ← IO.monoNanosNow
    let some (c, ds) := Fast.wotsCounter P 0 257 31 m ATTEMPTS 0 |
      throw (IO.userError "WOTS search exhausted")
    let t1 ← IO.monoNanosNow
    let old := scalarValues P S
    let fast := Fast.wotsValues P S 0 257 31
    let first := i % 2 == 0
    let (a, t) ← timeValues (if first then old else fast) ds
    let (b, u) ← timeValues (if first then fast else old) ds
    unless a == b && ds.sum == T do throw (IO.userError s!"WOTS mismatch at sample {i}")
    if i > 0 then
      trials := trials + c + 1
      search := search.push (t1 - t0)
      scalar := scalar.push (if first then t else u)
      packed := packed.push (if first then u else t)
  let us := fun (xs : Array Nat) ↦ (xs.qsort (· < ·))[xs.size / 2]!.toFloat / 1000
  IO.println s!"WOTS ({trials} trials over 96 messages): counter {us search} µs, scalar values {us scalar} µs, batched values {us packed} µs"

/-- Compare all address lanes and the encoding hash, including truncation
of oversized address fields and the fallback for unusual input lengths. -/
private def checkHeaders : IO Unit := do
  let message : Fast.Node := ⟨0x0123456789abcdef, 0xfedcba9876543210, 0x80ff⟩
  for size in [N - 1, N, N + 1] do
    let P := (List.range size).map fun i ↦ (31 * i + 127).toUInt8
    for tree in [0, 257, 2^24, 2^63, 0x0123456789abcdef, 2^64 + 31] do
      let leaf := 2^32 + 0x89abcdef
      for kind in [CHAIN, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, ENCODING] do
        let actual := verifyHeader P 2 tree kind leaf
        let expected := singleInit (treePrefix P 2 tree kind leaf).toArray
        unless unpack actual == unpack expected do
          throw (IO.userError s!"address mismatch for tree {tree}, kind {kind}, seed size {size}")
      for counter in [[], [1, 2, 3], [0, 0, 0, 0], [255, 128, 1, 0], [1, 2, 3, 4, 5]] do
        let actual := ViewVerify.wotsDigits P 2 tree leaf message counter
        let expected := Fast.digits P 2 tree leaf (Fast.writeNode message) counter
        unless actual == expected do throw (IO.userError "WOTS encoding hash mismatch")

/-- Compare every addressed endpoint, including partial batches, inactive
lanes, tied starts and missing digits. Exercise both kernels on every host. -/
private def benchRecovery : IO Unit := do
  checkHeaders
  let header := Fast.chainHeader ((List.range N).map Nat.toUInt8) 2 257 31
  let nodes : List Fast.Node := (List.range (V + 8)).map fun i ↦
    ⟨i.toUInt64 * 0x123456789abcdef, (131 * i + 71).toUInt64, (17 * i + 5).toUInt64⟩
  let four := Fast.recoverFour header
  let eight := fun (ds : List Nat) ↦
    let digits := ds.toArray
    Fast.Recover.run header (fun i ↦ digits[i]?.getD 0) (W - 1)
  let check := fun (xs ys : List Fast.Node) ↦ do
    unless xs.map Fast.writeNode == ys.map Fast.writeNode do
      throw (IO.userError "WOTS endpoint order or value mismatch")
  let checkDigits := fun (ds : List Nat) (vs : List Fast.Node) ↦ do
    let expected := vs.zipIdx.map fun (v, i) ↦
      let d := ds.getD i 0
      Fast.chainNodesWith header i v (List.range' d (W - 1 - d))
    check expected (four ds vs)
    check expected (eight ds vs)
    check expected (Fast.recoverNodes header ds vs)
  for n in [:nodes.length + 1] do
    checkDigits ((List.range n).map fun i ↦ (i * 11 + n) % W) (nodes.take n)
  let values := nodes.take V
  for d in [:W + 1] do
    checkDigits (List.replicate V d) values
  checkDigits [] values
  checkDigits [0, 15, 1, 16, 2 ^ 32] values
  -- Five copies sum to T, so each timed group requires 225 chain steps.
  let pattern := [3, 15, 8, 11, 14, 9, 10, 5]
  let timed := fun (f : List Nat → List Fast.Node → List Fast.Node) ds ↦ do
    let t ← IO.monoNanosNow
    let ys := f ds values
    return (ys, (← IO.monoNanosNow) - t)
  let mut fours := #[]
  let mut eights := #[]
  for i in [:101] do
    let ds := (List.range V).map fun j ↦ pattern.getD ((i + j * 7) % pattern.length) 0
    unless ds.sum == T do throw (IO.userError "bad recovery benchmark digits")
    let first := i % 2 == 0
    let (a, t) ← timed (if first then four else eight) ds
    let (b, u) ← timed (if first then eight else four) ds
    check a b
    if i > 0 then
      fours := fours.push (if first then t else u)
      eights := eights.push (if first then u else t)
  let us := fun (xs : Array Nat) ↦ (xs.qsort (· < ·))[xs.size / 2]!.toFloat / 1000
  IO.println s!"WOTS recovery ({V} chains): four {us fours} µs, eight {us eights} µs"

def main (args : List String) : IO Unit := do
  if args == ["--recovery"] then return ← benchRecovery
  if args == ["--wots"] then return ← benchWots
  if args == ["--randomizer"] then return ← benchRandomizer
  if args == ["--trees"] then return ← benchTrees
  if args == ["--fors"] then return ← benchFors
  if args == ["--leaves"] then return ← benchLeaves
  let (file, enforce) ← match args with
    | [file] => pure (file, false)
    | [file, "--check"] => pure (file, true)
    | _ => throw (IO.userError "usage: benchVerify (--recovery|--wots|--randomizer|--fors|--trees|--leaves|CORPUS [--check])")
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
    let buffer := input.signature.toByteArray
    let buffered ← median current (fun pk msg _ ↦ Fast.verifyBuffer pk msg buffer) 60
    IO.println s!"valid case {i}: single-block {singleBlock / 1000} μs, fast {fast / 1000} μs, buffered {buffered / 1000} μs"
    IO.println s!"  difference from scalar baseline: {(fast.toFloat - baseline.toFloat) / 1000000} ms"
    let stages ← phaseMedians current
    IO.println s!"  phase medians (μs): buffer {stages[0]!}, digest {stages[1]!}, FORS {stages[2]!}, WOTS {stages[3]!}, climbs {stages[4]!}, root {stages[5]!}"
    worst := max worst fast
  IO.println s!"scalar baseline {baseline / 1000} μs, 3× target {3 * baseline / 1000} μs, slowest median {worst / 1000} μs"
  if enforce && worst > 3 * baseline then
    throw (IO.userError "verification exceeded three times the scalar baseline")
