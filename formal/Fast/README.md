# The fast implementation: what is proved and what is trusted

`Fast/` holds the code that the `fast` runner executes. Every function the runner calls has a
proved equality to the readable reference in [Scheme/Core/Reference.lean](../Scheme/Core/Reference.lean)
for every input. The reference in turn computes what the reviewed specification computes.
This page lists those equalities and the checks that enforce them. It also states what the
compiled executable trusts beyond them.

## From the audited text to the fast code

1. **The audited text and `Spec`.** [Audit/Pinda3cf13/](../Audit/Pinda3cf13) is the specification
   at the audit pin, verbatim. `scripts/check_audit_copy.py` checks it against the pin's
   Git blobs. [Audit/Migration.lean](../Audit/Migration.lean) proves `keygen_eq`, `sign_eq`,
   `verify_eq` and `randomizer_eq` between it and this tree's `Spec`.
2. **`Spec` and the readable reference.** `Spec` computes with Keccak-f[1600] as an oracle. Run
   against the permutation itself, it returns what the readable `Spec.Gen` functions return
   with `Spec.concreteHashes`. The statements are `Implementation.simulateQ_keygen`,
   `simulateQ_sign`, `simulateQ_verify` and `reference_hashes_eq`. The `ref` runner executes
   exactly these `Spec.Gen` functions.
3. **The readable reference and `Fast/`.** The table below lists each equality.
   [Statements/Implementation.lean](../Statements/Implementation.lean) composes it with step 2 to
   give the `*_reviewed` theorem. [StatementsCheck.lean](../StatementsCheck.lean) pins those
   statements.
4. **The shared Keccak.** The packed permutation, sponges and four-way batching come from
   `HashSigTools`. See [vendor/hashsig-tools/HashSigTools/Fast/README.md](../vendor/hashsig-tools/HashSigTools/Fast/README.md).

| Runner operation | Fast function | Reference | Equality | Against the reviewed spec |
| --- | --- | --- | --- | --- |
| hashes | `Fast.hashes` | `Spec.concreteHashes` | `Implementation.runner_hashes_eq` | `keccak256_eq_reviewed`, `shake256_eq_reviewed` |
| key generation | `Fast.prepare`, which keeps tree levels as arrays, hashes Merkle parents four at a time and generates WOTS leaves eight at a time, one leaf per lane (`Fast.LeafBatch.generateTree`, below): the eight SHAKE256 streams, each of the 40 chains and the eight compressions run as eight-way permutations, and every value stays interleaved between them. Other public seed lengths and long seeds take `Fast.wotsPkNode` leaf by leaf | `Gen.keygen concreteHashes` | `Fast.prepare_eq`, after `PreparedKey.toSecretKey` | `prepare_eq_reviewed` |
| parallel key generation (`fast --parallel`, `fast-native --parallel`) | `Fast.prepareUsing true`, which runs the standard profile's 1,024 WOTS leaves as 128 tasks of one eight-leaf batch each (`wotsChunkSize`) and joins them in index order through `parallelChunks`; `Fast.prepare` is `prepareUsing` with tasks only from height 20 (the automated profile) | `Gen.keygen concreteHashes` | `Fast.prepareUsing_eq`, for either schedule | `prepareUsing_eq_reviewed` |
| parallel signing (`fast --parallel`, `fast-native --parallel`) | `Fast.signParallel`, which runs the 17 FORS trees as 17 tasks (`forsOpenings true`, `Fast.runParallel`) and the two lower layers as two tasks, each opening its tree from four tasks of eight leaves (`wotsOpening` with `parallel := true`) and signing the root below with WOTS (`layerJob`). The three WOTS signatures are independent: the layer-1 signature signs the layer-0 tree's root and the top signature the layer-1 tree's root, both known from the openings. Before reading requests, the runner starts 64 short tasks at once (`Fast.startWorkers`), so the pool has idle workers ready; otherwise a burst of tasks queued while one worker is idle runs on that worker alone | `Gen.sign concreteHashes`, with `key.toSecretKey` | `Fast.signParallel_eq`, through `signParallel_signPrepared` and `runParallel_eq` | `parallel_sign_eq_reviewed` |
| signing | `Fast.signPrepared`: the FORS trees opened eight at a time, one tree per vector lane (`Fors8.openings`, called through `Fors.mapDerived` and `Fast.forsBatch`). Their SHAKE secret streams are squeezed together straight into rows of eight nodes (`Fors8.secrets`, the shared `Squeeze8.rows17`), each level of the eight trees is hashed as rows, with each lane's tree index in an interleaved template and the position within the level shared by all lanes (`Fors8.templates`, `leafWide`, `parentWide`, `leafRow`, `parentRow`, `merkle`), and only the selected secret and siblings are serialized. A seventeenth tree is squeezed alone and opened as eight subtrees of 128 leaves, one per lane, hashed by the same row code (`Fors8.subtrees`); the eight subtree roots are combined into the last three levels and the opening is read from both parts (`Fors8.single`, through `Fast.forsSingle`). The two lower WOTS trees are opened from their 32 leaves, generated eight per vector (`LeafBatch.generate`), and their complete Merkle levels (`Fast.wotsOpening`). WOTS chains are sorted by length, advanced together through their common steps and restored to signature order (`Fast.SignChains.run`) | `Gen.sign concreteHashes`, with `key.toSecretKey` | `Fast.signPrepared_eq`; each lane of `Fors8.openings` is the one-tree opening `forsEntry` (`Fors8.openings_get`), and so is `Fors8.single` (`single_eq`, `forsSingle_eq`), through the subtree lemmas in [Proof/Fast/Subtree.lean](../Proof/Fast/Subtree.lean) | `prepared_sign_eq_reviewed` |
| verification of a list | `Fast.verify`, which copies the signature list once into a buffer, stopping after at most `SIG + 8` bytes (`Fast.signatureBuffer`), and verifies views of it. The message digest's FORS indices are read five bytes at a time (`Fast.digest`), WOTS values are decoded straight from the buffer (`ViewVerify.readNodes`), the 40 WOTS endpoints and 17 FORS roots are packed straight into seven and three blocks respectively (`Fast.VerifyCompression.wots`, `fors`), the 34-byte seed and address prefix is packed into five lanes (`Fast.verifyHeader`), and the WOTS encoding hash is computed from the packed message node (`ViewVerify.wotsDigits`). The hypertree authentication paths are climbed straight from the buffer (`ViewVerify.climbPath`). For WOTS, `Fast.recoverNodes` groups chains by their full starting digit. `Fast.Recover.run` selects each lane's signature value at its start and uses `Chain8.continue8` once all eight lanes have started. `Fast.Recover.runFour` aligns four chains before their shared suffix. Both restore endpoint order by chain index (`group`, `scatter`). FORS openings climbed eight at a time through `hashEight` with siblings read in place from the signature buffer (`ViewVerify.openingRoots`, `forsClimb8`), each 20-byte node bounds-checked once and read with `uget` (`Span.node`), with zero-padded reads for short spans | `Gen.verify concreteHashes` | `Fast.verify_with_fast_hashes` | `verify_eq_reviewed` |
| verification of a `ByteArray` | `Fast.verifyBuffer`, the same verifier over the caller's array without copying | `Gen.verify concreteHashes` on `sig.data.toList` | `Fast.verifyBuffer_eq` | `verifyBuffer_eq_reviewed` |
| randomizer search | `Fast.randomizer`: for the standard 120-byte input, eight counters per `Eight.permute8` from one padded template, testing only the top-layer leaf and decoding the full digest for the winning counter; the reference search otherwise and for the final partial batch | `Gen.randomizer concreteHashes` | `Fast.randomizer_eq` | `Implementation.fast_randomizer_eq` |
| WOTS counter search | `Fast.wotsCounter`: eight candidates per `Eight.permute8` when the eight-way switch is on, four per batch otherwise, testing only the three digest lanes the digit sum needs | `Gen.wotsCounter concreteHashes` | `Fast.wotsCounter_eq` | `Implementation.wotsCounter_eq` |

## Eight leaves per vector

[LeafBatch.lean](LeafBatch.lean) keeps row `r` of each interleaved state (`Eight.Wide`) as word `r`
of eight leaves. The eight SHAKE inputs differ only in the key-pair index (`withLeaf`) and squeeze six
blocks; each of the 40 chains reads its 20-byte start from those rows and runs its 15 steps for all
eight leaves (`Chain8.runNodes`, with the chain index ORed into a leaf template interleaved once per
batch, `withHeight8`); each endpoint goes into the rows of the seven compression blocks behind the
42-byte header, and the eight compressions absorb together through `Compression`'s packed layout.
The straight-line schedule [Leaf8Layout.lean](Leaf8Layout.lean) is generated by
`python3 -m hashsig_tools.leaf8_layout --chains 40 --namespace leanSphincs.Fast.LeafBatch Fast/Leaf8Layout.lean`
(in `formal/`, with `PYTHONPATH=vendor/hashsig-tools/python`). [Proof/Fast/LeafBatch.lean](../Proof/Fast/LeafBatch.lean)
has the kernel check by unfolding that every lane computes the one-leaf list schedule
(`leaf8Gen_lanes`, added with the shared `kernel_rfl_theorem`), then substitutes the real
permutation and chains (`Eight.permuteWide_eq`, `Chain8.runNodes_lanes`) to reach `wotsPkNode` at
each index (`run8_eq`, `generate_eq`). Endpoints and other even counts of nodes behind a 42-byte
header are compressed without serializing them (`Fast.compress`, `Compression.digest_eq`).

## Eight FORS trees per vector

[Fors8.lean](Fors8.lean) opens eight of the 17 FORS trees together, one tree per lane, with every
value kept as rows: the eight secret streams are squeezed together into 1,024 rows of eight nodes
(`secrets`, through the shared generated `Squeeze8.rows17`), and each tree level is one row array.
Every hash of a level has the same shape in all eight trees. Tree `c`'s index at level `z` and
position `i` is `c * 2^(A - z) + i` with `i < 2^(A - z)`, so its four address bytes are the OR of the
two parts (`Chain20.stepHigh_or`, `stepLow_or`): the lane's part sits in an interleaved template
built once per level (`templates`), and the loop ORs in the position, the same for every lane
(`leafWide`, `parentWide`). [Proof/Fast/Fors8.lean](../Proof/Fast/Fors8.lean) reduces each lane to the
scalar hash of its block (`lane_leafWide`, `lane_parentWide`, `Leaf8.lane_permuteWide`), each row to
the one-tree leaves and `parentLevel` (`leafRow_lane`, `parentRow_lane`), the levels to `merkleNodes`
(`merkle_lane`) and the squeezed rows to `Fors.single` (`secrets_lane`), and so each lane of the
openings to `forsEntry` (`openings_get`). These hashes use `Eight.permuteWide` whatever the
eight-way switch says, as the leaf batches do.

Each equality holds for every argument. That includes keys, messages and signatures of the
wrong length, every tree height, and every search limit and start. No theorem assumes a
well-formed input. The proofs use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`;
[AxiomsCheck.lean](../AxiomsCheck.lean) checks every declaration under `Fast`, `Proof` and
`HashSigTools` in every module of those libraries except the vendored runner tooling and tests
(`HashSigTools.Runner.…`, `HashSigTools.Tests.…`).

## Running the reference at fast speed

[Csimp.lean](Csimp.lean) turns these equalities into `@[csimp]` theorems. In code compiled after
`import Fast.Csimp`:

- `Spec.concreteHashes` becomes `Fast.hashes`, so the readable `Spec.Gen` functions run with the
  fast hashes;
- `Spec.F1600.keygen`, `sign`, `verify`, `randomizer` and `wotsCounter`, which are the reference
  at Keccak-f[1600], become `Fast.keygen`, `Fast.sign`, `Fast.verify`, `Fast.randomizer` and
  `Fast.wotsCounter`;
- the shared readable Keccak functions become the packed ones.

`Fast.keygen` and `Fast.sign` wrap the prepared-key functions in the reference's `SecretKey`
type. A program written against the reference therefore gets the fast code with the same results.
Code compiled before the import, including the `ref` runner, is unchanged.

Three test modules check the compiled IR. `HashSigTools.Runner.CompiledCalls` follows every call
from a definition.

- [Tests/Csimp.lean](../Tests/Csimp.lean): each probe that names the reference reaches the fast
  function and never the readable `Keccak.round`. The readable `concreteHashes` still does. Each
  `@[csimp]` theorem is also restated against the reference expression it replaces.
- [Tests/ReferenceRunnerCalls.lean](../Tests/ReferenceRunnerCalls.lean): the `ref` runner's
  `main` reaches `Keccak.round`. Its import graph contains no packed permutation.
- [Tests/FastRunnerCalls.lean](../Tests/FastRunnerCalls.lean): the `fast` runner's `main`
  reaches `FastKeccak.permute` and the four-way `wideRounds`, and never `Keccak.round`.

The differential campaigns therefore compare two separately compiled programs.

## What the fast executable trusts

The equalities are about Lean definitions. The executable runs their compiled code, so it also
trusts the following:

- Lean's compiler, from definitions through IR to C.
- Lean's runtime and its task scheduler. Automated key generation, and standard key generation
  and signing under `--parallel`, evaluate independent jobs with `Task.spawn`
  ([Parallel.lean](Parallel.lean)), and the result is the same pure value.
- The toolchain's built-in `@[extern]` implementations of `UInt8`, `UInt64`, `Nat`, `List`,
  `Array` and `ByteArray` operations in `Init`.
- The C compiler and linker shipped with Lean, and the C library.
- The line protocol in [Runner/Protocol.lean](../Runner/Protocol.lean) and
  `HashSigTools.Runner.Protocol` parse and print JSON. The parser, dispatcher and output
  formatting remain trusted. For a parsed verification request,
  [`Hex.verifyRequest_eq`](../Tests/Hex.lean) proves that decoding straight into a
  `ByteArray` and calling `Fast.verifyBuffer` gives the reference verdict or the same error.
  The reference and trace paths keep the shared list decoder.

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `scripts/CheckFastImports.lean`, `scripts/CheckReferenceImports.lean` | `Formal` | a runner imports a module outside `Scheme.Core`, `Fast`, `HashSigTools.Fast` and the protocol (the reference may import neither `Fast` nor `HashSigTools.Fast`). They also fail when a runner links an `@[extern]` or `@[implemented_by]` override outside the toolchain, or the reference links an `@[csimp]` theorem |
| `Tests/*RunnerCalls.lean`, `Tests/Csimp.lean` | `Formal` (`lake build`) | the compiled fast runner misses the buffer path, a runner reaches the other runner's permutation, or a substitution does not take effect |
| `python3 -m hashsig_tools.linkcheck ref fast fast-native` | `Formal` | an executable contains a symbol defined by an archive outside the Lean toolchain. Lake links every dependency's `extern_lib` |
| `scripts/check_verify_protocol.py` | `Formal` | either fast runner differs from the reference on valid, mixed-case, malformed or missing verification fields |
| `scripts/check_runners.py` | `Formal` | `ref` and `fast` disagree on a corpus request, or exceed the memory or start-up budget. `--standard-signing` also has `fast` and `fast-native` reproduce the standard-profile public key and signature from `Tests/Spec.lean`, once serially and once with `--parallel` preparation and signing, and the whole corpus is replayed with `--parallel` |
| `benchVerify --trees`, `benchVerify-native --trees` | `Formal` | `Fast.wotsOpening` differs from the complete Merkle levels (`wotsLevels`) at 129 tree addresses across both lower layers |
| `benchVerify --leaves`, `benchVerify-native --leaves` | `Formal` | eight-leaf WOTS generation, with or without the per-tree templates (`generateTree`), differs from leaf-by-leaf `wotsPkNode`, on tails of 0–16 leaves, seeds around the rate boundary, a short public seed, and key-pair indices at each byte boundary up to 2^32 − 1 |
| `benchVerify --fors`, `benchVerify-native --fors` | `Formal` | `Fast.forsSign` differs from the reference `Gen.forsSign` on 16 selected indices or on an out-of-range index, its SHAKE secret streams differ, an opening of one tree differs from a precomputed tree for any of the 1,024 leaves or index 1,024, or the fused signer differs from the array-based one on any of 40 tree addresses. It also checks `Span.node` against `readNode` at every offset and length up to 19 bytes, `openingRoots` against `openingRoot` for 0–K openings, and that verification's `forsRoot` recomputes the signer's root on every sample |
| `benchVerify --recovery`, `benchVerify-native --recovery` | `Formal` | four-way recovery, eight-way `Recover.run` or `recoverNodes` differs from chain-by-chain recovery, on every prefix of up to V + 8 values, every uniform digit, mixed batches whose last start ranges from 0 to 16 or equals 2^32, an empty and an out-of-range digit list, or 101 timed digit patterns; the fixed WOTS or FORS layout differs from general compression on any tested length, or `verifyHeader` or `wotsDigits` differs from the byte-wise address and encoding hash, for every address kind, oversized tree addresses and seeds of N − 1, N and N + 1 bytes |
| `benchVerify --wots`, `benchVerify-native --wots` | `Formal` | `Fast.wotsValues` differs from scalar chain stepping on edge-case and mixed digit lists, a short public seed, seeds of 93–95 bytes (a SHAKE input of 135–137 bytes), or the digits that `Fast.wotsCounter` finds for 97 messages, or a found digit list does not sum to the target |
| `benchVerify --randomizer`, `benchVerify-native --randomizer` | `Formal` | `Fast.randomizer` and the reference `Gen.randomizer` return different results for 97 standard-key messages |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign` | fast Lean (`fast`, and `fast-native --parallel` for signing), the reference runner, `evm/sphincs.py` or leanVM disagree. The Solidity verifier is compared only under `--solidity`, which the scheduled campaign does not pass; run it locally as in the README |

### The CPU-specific build

`python3 -m hashsig_tools.native` builds `fast-native`. It recompiles the C that Lean generated
for the four-way and eight-way Keccak kernels with `-march=native` and LLVM's SLP vectorizer forced
on, and the scalar permutation (`HashSigTools.Fast.Keccak`) with `-march=native` alone, so it can use
native rotate and AND-NOT instructions. On AVX-512 hosts the scalar module also gets
`-mprefer-vector-width=256`, to avoid 512-bit stores when `permuteThree` clears its unused lanes. The eight-way module is compiled there with a shallower SLP search and LLVM's `-greedy-reverse-local-assignment`, which keep its 232 fixed rotations at full vector width and cut its vector stack accesses from 239 to 141; the definitions and proofs are unchanged. The scheme's own eight-lane modules, listed in [native-kernels.txt](../native-kernels.txt) (`Fast/Fors8`, `Fast/Counter`), get the same `-march=native`, 512-bit and SLP flags without re-elaboration. Key generation, signing, the searches and verification use these kernels. On a host with AVX-512 it also re-elaborates `HashSigTools.Fast.Chain8` with
`hashsig.eightChains=true`, so WOTS chains are advanced eight at a time instead of four. That is the
one Lean definition in which `fast-native` can differ from `fast`. `Chain8.batch8` reads it, and so
do `Fast.hashEight`, `Fast.runCounter`, `Fast.SignChains.run` and `Fast.recoverNodes`, through the exported global that `Chain8`'s object defines and
initializes; the native build replaces that object, so every reader sees `true`. The proofs are
checked with the switch `false`. They cover both values because the switch is `opaque`, and
`Chain8.batch8_eq`, `hashEight_eq` and `recoverNodes_eq` are proved by cases on it, and the
proofs for `runCounter` and `SignChains.run` reduce both branches to the same result. The script prints which schedule it chose, and the
[shared README](../vendor/hashsig-tools/HashSigTools/Fast/README.md#the-cpu-specific-build) gives
the details. The vector instructions are LLVM's. CI replays both corpora through it.
`scripts/fuzz_sign.py --fast-runner fast-native` and `scripts/fuzz_verify.py --fast-runner
fast-native` compare its keys, signatures and verdicts with the reference runner, Python and
leanVM, and the nightly campaign runs both. The result holds only for the CPU that built it, so
rebuild and replay on each machine.

## What is not covered

- Timing and other side channels. Nothing here is designed or checked to run in constant time.
- Erasing secrets from memory. A prepared key holds the secret seed until it is freed, and the
  runtime does not clear freed memory.
- Resource use beyond the corpus budgets in `check_runners.py`.
