# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of LeanSPHINCS. |
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/Core/`](Scheme/Core) | The Init-only reference for leanSPHINCS, Keccak-f, Keccak-256 and SHAKE256. |
| [`Scheme/Spec.lean`](Scheme/Spec.lean) | The reference algorithms instantiated with the model's oracle hashes. |
| [`Audit/`](Audit) | The scheme at the audit pin `da3cf13`, word for word, and the proof that `Scheme/` computes the same. See [AUDIT-DELTA.md](AUDIT-DELTA.md). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

[MAINTENANCE.md](MAINTENANCE.md) lists what each check guarantees, where it runs, and the rules for changing
the reference.

## Theorems

### Security and correctness

- `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random
  permutation model, at 159 bits, for one user. See [`SECURITYMODEL.md`](SECURITYMODEL.md) for nuances on the bit-security notion.
- `multiUserUnforgeabilityStandardSignMode` and `multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`):
  strong unforgeability for the multi-user setting: for up to `2^10`, `2^20`, `2^30` and `2^40` users (see
  [`SECURITYMODEL.md`](SECURITYMODEL.md) for more details).
- `correctness` (`Statements/Correctness.lean`): for a seed and a message, the signer returns a valid signature, except
  with negligible probability.

### Performance

- `fixedCostsStandardUsers` and `fixedCostsAutomatedUsers` (`Statements/Costs.lean`): worst-case costs of key
  generation and of verification.
- `signingCostStandardUsers` and `signingCostAutomatedUsers` (`Statements/Costs.lean`): worst-case cost of
  signing a message that an adversary chooses, except with negligible probability.

### Executable operations

[`Implementation.verify_eq_reviewed`](Statements/Implementation.lean) proves that the fast Lean
verifier agrees on every public key, message and signature with the oracle specification interpreted
over Keccak-f[1600]. [`Implementation.verifyBuffer_eq_reviewed`](Statements/Implementation.lean)
proves the same result for a signature supplied as a `ByteArray`.
The forward interpreter accepts any forward state function. The forward-only
query theorems for key generation, signing and verification are stated separately in `StatementsCheck.lean`.
That file also pins the results of concrete key generation, signing, Keccak-256 and SHAKE256
against the reviewed oracle computations evaluated over Keccak-f[1600].

The audit pin is upstream `da3cf13ac0e3fb9dc7acce7c0f375849a9830cc4`, the 160-bit scheme that
[`audit/audit-scope.md`](../audit/audit-scope.md) scopes. An earlier audit reviewed the 143-bit scheme at
`28e21de4740a7028094fc8ceb29faa6fbd8fcdd3`. [AUDIT-DELTA.md](AUDIT-DELTA.md) lists what changed
relative to the pin.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The security game (with several users), the definition of bits of security, the multi-user theorems and users of
both profiles are explained in [`SECURITYMODEL.md`](SECURITYMODEL.md).

[`MODELING.md`](MODELING.md) has the guidelines for defining and stating security notions; contributors, human or
agent, should read it before changing `Model/`, `Scheme/` or `Statements/`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.
`python3 scripts/check_audit_copy.py` checks that `Audit/Pinda3cf13/` is the text at the audit pin.

`python3 scripts/certificates.py regen` regenerates every certificate file in `Proof/Certificates/H30/`
(`B30` at 33,981,680 signatures, `B20` at 130,687 signatures including its tail heavy cover) and
`Proof/LifetimesH30.lean`, byte for byte, overwriting only the files it writes (requires Python 3.12 or later
and `numpy`; accepts `[ROOT]` and `--jobs N`).

## Native runners

[Fast/README.md](Fast/README.md) lists each function the fast runner calls with its equality to
the reference and to the reviewed specification. It explains the opt-in `@[csimp]` module that
runs reference code at fast speed, and states what the compiled runners trust beyond the proofs.

```sh
lake build ref fast HashSigTools.Runner.ImportPolicy
lake env lean scripts/CheckReferenceImports.lean
lake env lean scripts/CheckFastImports.lean
python3 scripts/check_runners.py --corpus Tests/RunnerCorpus.jsonl --standard-signing
```

The binaries are `.lake/build/bin/ref` and `.lake/build/bin/fast`. Each accepts one JSON request per
line and emits one response with an `ok` or `error` field. Hex strings encode bytes. A prepared key
stays in the process that generated it. `sign` returns `null` when the scheme returns no signature.
Both fast runners accept `--parallel` for [standard key generation](#parallel-standard-key-generation) and [signing](#parallel-signing).
For example, run `LEAN_NUM_THREADS=8 .lake/build/bin/fast-native --parallel`.
Standard key generation and signing default to serial execution. Automated key generation already
uses the task pool. The flag leaves verification unchanged.

Both import checks reject `extern` and check every `implemented_by` in project runtime modules.
The sole permitted override is Lean’s generated constructor index in `Scheme.Core`, whose
kernel and compiled bodies the guard checks.

| `op` | Request fields | `ok` value |
|---|---|---|
| `keccak` | `data` | 32-byte digest |
| `shake` | `data`, `size` (bytes) | Output bytes |
| `verify` | `pk`, `message`, `signature` | Boolean |
| `prepare` | `seed` (32 bytes), `profile` (`standard` or `automated`) | Object with `pk` and a numeric `key` |
| `sign` | `key`, `message` | Signature or `null` |
| `randomizer` | `P`, `root`, `message`, `height`, `start`, `limit` | `{R, index, indices}` or `null` |
| `wotsCounter` | `P`, `layer`, `tree`, `leaf`, `message`, `start`, `limit` | `{counter, digits}` or `null` |
| `verifyTrace` (reference) | `pk`, `message`, `signature`, optional `full` | `{valid, branch, hashes}` and, with `full`, the hash calls |

The bounded searches accept a starting value and a maximum number of attempts. Zero attempts
and an exhausted budget return `null`. The [implementation theorems](Statements/Implementation.lean)
cover every start and limit. The [runner fixtures](Tests/SigningSearches.jsonl) cover zero
attempts, exhaustion and success on the last allowed attempt. Randomizer cases also cover
each winning position in a batch, a carry out of the low 16 bits, wraparound of the
160-bit randomizer, a short tail and the general hashing path. WOTS cases
cover all eight winning positions, exhaustion before a match, and counters
beyond the four bytes encoded in the digest input.

The [worked example](WorkedExample.md) follows one public fixture seed through the native
reference runner. It gives the public key, the signature fields, and the recovered nodes in
verification order. `python3 scripts/worked_example.py --check` compares the checked-in guide
with the runner, and `--trace-output FILE` saves every verification hash input and output.

The checked-in corpus contains 95 concrete cases, generated by `scripts/make_fixtures.py corpus`. With `--standard-signing`,
the fast runner prepares the standard-profile key from the seed in [Tests/Spec.lean](Tests/Spec.lean)
both serially and with `--parallel`, then signs the corresponding message in each process.
Both public keys and signatures must match the verification fixture byte for byte.

The fast runner uses packed Keccak,
short-block absorption, and 20-byte nodes stored in two 64-bit lanes and a 32-bit tail. The
first four lanes of the 42-byte header are shared across all chains of a leaf. Each step fills in the
chain address and the preceding step's digest without serializing it. FORS and hypertree recovery
share a packed parent hash that inserts both children into the 82-byte input. FORS leaves use the
same unary block as WOTS.
The reference spells out verification in first-order definitions. The fast driver uses one
signature byte buffer with fixed-offset views and carries packed nodes from FORS through the
three hypertree layers to the root comparison. WOTS recovery reads the first 20 digest bytes as high and
low nibbles. The [counter search](Fast/Counter.lean) reuses the 62-byte prefix, writes the counter
into lanes 7 and 8, and tests the sum with a byte lookup table before allocating the 40 digits. The
[proof](Proof/Fast/Counter.lean) connects this test to the specification's big-endian
integer and its first successful counter. FORS signing reuses its header across all leaves.
Key generation and signing use the same packed chains and parent hashes.
Merkle construction stores packed nodes in arrays, and the prepared key retains byte encodings in
arrays for direct sibling lookup.

Add `--python-mutations 600 --seed 829` to run a seeded comparison of all verifier cases and 600
bit mutations against `evm/sphincs.py`. [`scripts/pysphincs.py`](scripts/pysphincs.py) loads it with
PyCryptodome's Keccak-256 and `hashlib`'s SHAKE256 after checking them against its own sponges.
Add `--solidity` to compare the same Fast Lean responses with the Geas verifier in
`evm/bytecode/`, deployed in Foundry and called through `ILeanSphincs.verify` (requires Foundry
and solc 0.8.39). The interface takes byte strings, so every case is included.

### Shared tooling

The [packed permutation](vendor/hashsig-tools/HashSigTools/Fast/Keccak.lean) groups the
24 rounds into six calls of four rounds each. Keccak and SHAKE consume full 136-byte
blocks directly from the input list. The [SHAKE256 implementation](vendor/hashsig-tools/HashSigTools/Fast/Shake.lean)
writes output bytes directly from packed lanes. Its [proof](vendor/hashsig-tools/HashSigTools/Proof/Shake.lean) covers
all input and output lengths. The readable and packed Keccak code, refinement proofs, line protocol, import
policy, and the Python campaign infrastructure live in
[`lean-hashsig-tools`](https://github.com/alexanderlhicks/lean-hashsig-tools).
[`UPSTREAM_REVISION`](vendor/hashsig-tools/UPSTREAM_REVISION) records the source commit for
this checkout's Lake path dependency. Update both consumers from that repository. The
vendored package lets CI build from its own checkout credentials. The import guard also
checks the shared modules and keeps the packed modules out of the reference executable.

### Differential campaign

The campaign has two stages. `scripts/fuzz_sign.py` generates keys from seeded 32-byte seeds and
signs seeded messages. Fast Lean, `evm/sphincs.py` and leanVM must return the same public keys and
signatures, and the native reference runner repeats a configurable subset. leanVM and
`sphincs.py` sign only with the standard profile. Every fresh signature must then pass all four
verifiers. The first two key seeds are all-zero and all-`ff`, and the first key also signs
all-zero, all-`ff` and wrong-length messages.

`scripts/fuzz_verify.py` then mutates valid signatures, keys and messages. It cycles through
signature regions and key and message fields, using the seed to choose the fixture, offset, and
replacement. `--extra-corpus` adds the fresh signatures from the first stage as fixtures. The
reference reports the branch it actually reached, and the report counts reach by branch and
mutation kind. Generate a Markdown table with `--coverage-table FILE`. The top path is split into
levels 0 through 9 and levels 10 through 19. A separate surrogate mutation uses only
standard-profile fixtures, where those upper siblings stand in for pruned subtrees. Top-path
changes can reach the final root comparison because the verifier reads them after its last WOTS
counter check. For each valid fixture and layer,
`counterRegrind0` through `counterRegrind2` find a different valid digit vector at that layer
and update subsequent counters so every digit check passes. The WOTS values and paths stay
as signed. The reference must reject each case at the root.

The campaign requires PyCryptodome. The command below builds the leanVM comparator on x86-64 Linux
from the [leanVM bindings 0.25.0 release](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.25.0),
commit `9e2be15fa108cebd2b374f20e7e5955af6cacdbf`, which implements the 160-bit specification. The
release archive contains the compiled native library used by the Zig binding. Solidity comparisons
also require Foundry and solc 0.8.39.

```sh
lake build ref fast
gh release download bindings-v0.25.0 --repo leanEthereum/leanVM \
  --pattern lean-pq-zig-0.25.0.tar.gz --dir .lake
(cd .lake && echo '24ebc6a3842b9557d8ed9894a236922661c7df11bcd11e56f6fd6a54cc1f0cf4  lean-pq-zig-0.25.0.tar.gz' | sha256sum -c -)
tar -xzf .lake/lean-pq-zig-0.25.0.tar.gz -C .lake
cc -shared -Wl,--whole-archive .lake/lean-pq-zig-0.25.0/native/x86_64-linux-gnu/liblean_pq_native.a \
  -Wl,--no-whole-archive -ldl -lpthread -lm -o .lake/libleanvm.so
python3 scripts/fuzz_sign.py --seed 20261215 --keys 8 --automated-keys 1 --messages 6 \
  --reference-messages 1 --workers 4 --leanvm .lake/libleanvm.so \
  --emit-valid .lake/campaign/fresh-valid.jsonl --report Tests/SigningCampaign.md
python3 scripts/fuzz_verify.py --seed 829 --mutations 16384 --workers 4 \
  --extra-corpus .lake/campaign/fresh-valid.jsonl --leanvm .lake/libleanvm.so --solidity \
  --coverage-table Tests/VerificationCoverage.md
```

Each stage appends disagreements to a mismatch file under `.lake`, with the original request and
every answer. Pass `--replay` with that file to rerun those requests. Requests with keys or messages of the
wrong length go through the typed Solidity ABI too: `ILeanSphincs` returns `false` for them.

The results below come from the 160-bit parameters with leanVM bindings 0.25.0, for both the
portable and the native fast runner. The seed-20261215 signing run generated nine keys and made 57 signing requests. It found no
disagreements: eight public keys and 51 signatures or refusals each from leanVM and `sphincs.py`,
one key and one signature from the reference runner, and 54 fresh signatures accepted by all four
verifiers ([signing table](Tests/SigningCampaign.md)). The seed-829 verification run with 16,384
mutations, 60 valid controls and 180 regrinds reached all seven reject classes. It found no
disagreements in 16,624 comparisons each with leanVM, `sphincs.py` and the Geas EVM verifier.
The [region-by-exit table](Tests/VerificationCoverage.md) records where each mutation stopped.
Every `counterRegrind` case passed all digit checks and was rejected at the root.

`.github/workflows/formal-campaign.yml` runs both stages every night with the date as the seed, six
keys and six messages per key, and 8,192 verification mutations, and uploads the reports and any
mismatches. It runs a short version on pull requests that change the campaign scripts.

### Four-way and eight-way Keccak

The [four-way](vendor/hashsig-tools/HashSigTools/Fast/Four.lean) and
[eight-way](vendor/hashsig-tools/HashSigTools/Fast/Eight.lean) kernels
interleave corresponding 64-bit words and apply the same Lean round to
each state. The [four-way proof](vendor/hashsig-tools/HashSigTools/Proof/Four.lean)
and [eight-way proof](vendor/hashsig-tools/HashSigTools/Proof/Eight.lean)
equate each permutation to independent scalar calls in input order.

The [eight-chain loop](vendor/hashsig-tools/HashSigTools/Fast/Chain8.lean)
interleaves the templates once and feeds each digest into the next step.
It takes two groups of ten SHAKE lanes at a time and uses the four-chain
loop for a final unpaired group. The [chain proof](vendor/hashsig-tools/HashSigTools/Proof/Chain8.lean)
shows that one batch of eight gives the same results as two batches of four
for every step count. It covers both settings of the build option, preserves
input order and handles incomplete groups.

The [four-chain loop](vendor/hashsig-tools/HashSigTools/Fast/Chain20.lean) takes
a starting step and a count. It keeps the Keccak states interleaved between
steps and feeds the first 20 bytes of each digest directly into the next input.
The generated C can reuse the 800-byte state when it has a single owner.
The [loop proof](vendor/hashsig-tools/HashSigTools/Proof/Chain20.lean) equates
the result to four scalar chains for arbitrary templates, inputs, starting steps
and counts, including zero.
The proof covers the Lean definitions. Lean's compiler and LLVM generate the
machine instructions and remain part of the trusted toolchain.

[Fast.verify](Fast/Verify.lean) copies the signature list into a byte buffer
in one pass. Every eight bytes it checks whether the buffer already exceeds
the signature length. The driver checks the exact length before reading any
opening. The [copy proof](Proof/Fast/Verify.lean) shows that the copy either
preserves the whole list or leaves an oversized buffer for an oversized
input. Call `Fast.verifyBuffer pk message signature` to reuse an existing
`ByteArray` without copying the signature. Both entry points have
[equivalence proofs](Statements/Implementation.lean) against the reviewed
verifier on arbitrary inputs.

For a JSON `verify` request, the fast runner [decodes the signature](Runner/Fast/Hex.lean)
directly into a byte buffer and calls `Fast.verifyBuffer`. It builds a 256-byte
table once from the hex digit classifier. The proof checks that the lookup
agrees with the classifier on every input byte. The reference runner
and trace requests retain the shared list decoder. If the fast decoder encounters
malformed input, the shared decoder determines the error. The
[request proof](Tests/Hex.lean) covers both verdicts and error messages for
every parsed JSON value. Run `python3 scripts/check_verify_protocol.py` with
either `--runner fast` or `--runner fast-native` to compare compiled replies.

The verifier reads 40 WOTS digits from the first 20 digest bytes.
[Both recovery schedules](Fast/Recover.lean) group chains by starting
digit in 16 buckets. Each chain keeps its original index for the hash
address and its slot in the output array. Values above 15 go in the
last bucket with their actual start intact.

On AVX-512, each layer runs five batches of eight. Each batch starts at
its smallest digit. A mask selects each signature value through its first
step. Once the last lane starts, the rest of the batch uses
`Chain8.continue8` without further selections. A chain already at its
endpoint keeps its signature value.

[Four-way recovery](vendor/hashsig-tools/HashSigTools/Fast/Chains.lean)
advances longer chains individually until all four have the same number
of steps left. Grouping by the full digit lets consecutive groups of four
span bucket boundaries. Across the 18 layers in the six valid fixtures,
the mean number of scalar steps per layer fell from 73.7 to 20.6. The
remaining steps run four at a time. Each layer still performs 225 chain
steps in total. Key generation starts all chains at zero and skips grouping.

The [recovery proof](Proof/Fast/Recover.lean) covers arbitrary starting
positions, tied digits and incomplete batches. The
[verifier proof](Proof/Fast/Wots.lean) shows that either schedule produces
the same ordered endpoints as scalar recovery. The compiled `--recovery`
check also varies the final start of a mixed batch from 0 through 16
and tests a start of 2^32.

A local paired benchmark compared buffered verification with the recovery
code at `032d73e`. The median time saving was 4.1% with eight lanes on
AVX-512 and 7.4% with four lanes in the portable build. Both versions ran
in the same process, alternating order for 300 timed calls per signature
after 20 warmups. We paired the medians by signature, CPU and round
(six fixtures, CPUs 4, 16, 22 and 25, three rounds). The host was shared.

[Leaf generation](Fast/LeafBatch.lean) handles complete batches of eight
leaves together, from SHAKE through WOTS compression. With 20-byte public
seeds and secret seeds shorter than 94 bytes, it reuses templates for the
whole tree. Short batches and other seed lengths use `wotsPkNode`. The
[batch proof](Proof/Fast/LeafBatch.lean) shows that the resulting leaves
agree with mapping `wotsPkNode` over the indices in order. The
[signing proof](Proof/Fast/Signing.lean) applies that result to both serial
and parallel tree construction.

Both lower WOTS trees have height five. [Signing](Fast/Signing.lean)
uses the shared [tree builder](vendor/hashsig-tools/HashSigTools/Fast/Tree8.lean)
to hash two batches of eight WOTS leaves directly into eight parents.
It saves a sibling from each of the first two levels, then uses the
general Merkle code on the final eight nodes. The prepared top tree
still retains all its levels for subsequent signatures.

The [leaf source](Fast/LeafSource.lean) passes the actual indices of each
lower tree or parallel chunk to the batched generator.
Its [proof](Proof/Fast/LeafSource.lean) and
[shared tree proof](vendor/hashsig-tools/HashSigTools/Proof/Tree8.lean)
feed into [`wotsOpening_eq`](Proof/Fast/Signing.lean), which proves that
the root and authentication bytes agree with the complete tree.

For 20-byte public seeds, `wotsPkNode` uses a
[packed SHAKE256 reader](vendor/hashsig-tools/HashSigTools/Fast/ShakeChains.lean).
It collects the 17 output lanes of each block and unpacks ten lanes at a time
into four 20-byte starting values. Six SHAKE blocks supply all 40 starts
without building an 800-byte list or a list of starting nodes. The
[proof](vendor/hashsig-tools/HashSigTools/Proof/ShakeChains.lean)
covers groups spanning blocks and preserves the byte order and chain indices.
Public seeds of lengths other than 20 bytes use the general byte path.

[Verification compression](Fast/VerifyCompression.lean) packs pairs of
20-byte nodes into five words, carrying two bytes from the 42-byte header
through each pair. The 40 WOTS endpoints take six full blocks and a padded
block. For the 17 FORS roots, the last root supplies two more words and
leaves six bytes before padding. Both layouts share the first two blocks.
The [proof](Proof/Fast/VerifyCompression.lean) checks both schedules against
the [general compressor](Fast/Compression.lean), which handles other input
sizes. The `--recovery` check exercises the exact sizes and adjacent lengths.

[FORS signing](Fast/Fors.lean) squeezes eight independent SHAKE256 streams
together. Ten rate blocks contain exactly 68 secrets of 20 bytes each.
The reader unpacks 15 such groups directly from the states, then takes
the first ten lanes of the next group for the final four secrets. Each tree
has 1,024 secrets. Only the selected secret is serialized for its opening.
The signer finishes each batch of eight trees before squeezing the next.
Partial batches use the same layout with scalar SHAKE. The
[FORS proof](Proof/Fast/Fors.lean) checks the stream order, tree numbers,
leaf addresses and selected secret, including out-of-range indices.

The [FORS tree builder](Fast/ForsTree.lean) hashes 16 leaves and immediately
combines them into eight parents. At each of the first seven levels it saves
the requested sibling and passes the parents to the next level in groups
of four. Only the last eight nodes and their ancestors use the general
array-based tree builder. This avoids storing 2,032 array entries per tree.
The [tree opening proof](Proof/Fast/ForsTree.lean) establishes equality of
the root and path for any sibling selection function. The
[signing proof](Proof/Fast/Signing.lean) checks that collecting the openings
in batches preserves the order of the roots and signature bytes.

[Merkle construction](Fast/Tree.lean) computes the address prefix and
global index offset once per level for both FORS and WOTS trees. Full
batches of eight parents or FORS leaves use one eight-way permutation on
AVX-512 and two four-way permutations elsewhere. Four remaining parents
share a permutation, with up to three final parents hashed individually.
The [tree proof](Proof/Fast/Tree.lean) shows that every level matches the reference,
so the authentication paths and roots agree.

[The FORS verifier](Fast/ViewVerify.lean) processes the first 16 of the 17
openings in two batches of eight. Each leaf hash and each of the ten parent levels uses
one eight-way permutation per batch on AVX-512 or two four-way permutations
elsewhere. The paths share the height, tree stride and sibling offset at
each level. Reading siblings directly at that offset avoids building lists
of spans and indices. The [proof](Proof/Fast/ViewVerify.lean) uses the
verified signature length to show that each opening contains one leaf
and exactly ten siblings, then relates the batched traversal to independent
scalar climbs. The remaining opening runs a scalar climb.

The [node reader](Fast/Signature.lean) checks that all 20 bytes fit the span
and that their offsets fit a machine word. It then uses `ByteArray.uget`
with a [proof](Proof/Fast/Signature.lean) that the address arithmetic
cannot wrap and every read is in bounds. Other spans use natural-number
offsets and zero padding. The result agrees with the list reader for every
span, including a short view into a longer buffer.

The [WOTS counter search](Fast/Counter.lean) tests eight consecutive candidates
on AVX-512 for the standard 62-byte prefix, one per lane of an interleaved block
built once, rewriting only the two counter words per round (`counterWide`). It sums the 40 nibbles in a
16-bit accumulator directly from three digest lanes. The sum is at most 600.
Only a hit needs a full digest vector, which the eight-way path recomputes
once. Other builds, unusual prefixes and short tails use groups of four
and up to three individual trials. The [proof](Proof/Fast/Counter.lean)
preserves the earliest successful counter and its digits.

The [WOTS signer](Fast/Wots.lean) unpacks 40 secrets directly from SHAKE
lanes. The [chain loop](Fast/SignChains.lean) sorts the secrets by the number
of steps each needs, retaining the original index for every hash address.
Each group runs together for the length of its shortest chain. The longer
chains finish individually. The signer restores index order before writing
the signature. The [proof](Proof/Fast/SignChains.lean) covers arbitrary
lengths, ties, zero steps and incomplete batches. The
[WOTS proof](Proof/Fast/Wots.lean) connects the result to the byte-level
reference, including the fallback for unusual public seed lengths.

The [randomizer search](Fast/Search.lean) packs the 120-byte input once
and updates two bytes of lane 2 for each candidate. It permutes eight
states together and reads the hypertree index from digest bytes 22–26.
It checks the candidates in order and recomputes the full digest once
for the first success to obtain all 17 FORS indices. Near a carry it
advances one candidate at a time and rebuilds the template. The final
one to seven attempts, full-height keys, nonstandard input lengths and
starting values outside the 160-bit range use the original search.
The [proof](Proof/Fast/Search.lean) covers padding, index extraction,
first success, wraparound and exhaustion. Both the fast runner and
the signer use this implementation.

`lake build fast` builds the portable executable. To let LLVM use the local CPU's
vector instructions, run the following from `formal/` with the pinned Lean toolchain.

```sh
export PYTHONPATH=vendor/hashsig-tools/python
python3 -m hashsig_tools.native
python3 scripts/check_runners.py --runner fast-native --fast-only --corpus Tests/RunnerCorpus.jsonl --standard-signing
python3 scripts/check_runners.py --runner fast-native --fast-only --corpus Tests/SigningSearches.jsonl
```

The helper builds `fast`, targets the scalar, four-way and eight-way Keccak
kernels to the host CPU and links `.lake/build/bin/fast-native` separately.
Only the parallel kernels receive aggressive lane vectorization flags.
On AVX-512 hosts the scalar Keccak module requests a 256-bit vector width
to avoid 512-bit stores when clearing unused output lanes.
On x86-64 with AVX-512F the helper
enables `hashsig.eightChains` and raises the inlining threshold for the
eight-way permutation so eight rounds can share one function body. Other
native targets and the portable build use four-chain batches and keep
pairs of rounds separate. The choice is fixed at build time. The native
binaries on the test host used 256-bit and 512-bit vector rotates and
ternary logic. Rebuild on each target machine and after source changes.

### Earlier measurements

The measurements in the following sections were taken on the 143-bit parameters (18-byte nodes,
leanVM 0.23.0), before the port to the 160-bit specification. They record why each optimization
was kept, not the current speed. Several of the paths they time are simplified for now, as
described above, and the measurements have yet to be repeated.

### AVX-512 register use in eight-way Keccak

The [native builder](vendor/hashsig-tools/python/hashsig_tools/native.py)
uses an LLVM SLP recursion limit of 20 and
`-greedy-reverse-local-assignment` only for the fused AVX-512
[`Eight` module](vendor/hashsig-tools/HashSigTools/Fast/Eight.lean).
SLP groups scalar operations into vector instructions. With Lean 4.36.0
on the test host, depth 20 kept all 232 fixed rotations in
`Eight.eightRounds` at 512 bits. Giving shorter live ranges priority
during register allocation then reduced spills. The allocator change
alone gave no clear speedup.

GNU `objdump -d -Mintel` showed 239 instructions referencing
`ZMMWORD PTR [rsp` in the previous function and 141 in the new one.
These are static counts across all branches, including allocation paths.
The Lean definitions and proofs are unchanged. The proofs cover the
permutation, while the tests check the compiled code.

The following measurements compare HashSigTools `15b873a` with
`64dd4af` on a shared AVX-512 VM. Times are medians across runs.
Savings are the median percentage reduction within matched pairs, so
they can differ from the ratio of the two medians.

| Operation | Previous | Current | Paired savings | Current faster |
| --- | ---: | ---: | ---: | ---: |
| Standard key preparation | 54.80 ms | 50.83 ms | 6.10% | 44/48 |
| Signing | 15.33 ms | 14.64 ms | 4.03% | 32/48 |
| Eight-way WOTS recovery | 28.81 µs | 27.54 µs | 4.01% | 29/32 |
| Buffered verification | 219.5 µs | 211.5 µs | 4.39% | 32/48 |

We alternated warmed JSON runners on CPUs 10, 12, 13 and 14 for 12
pairs per core after warm-up. Each runner prepared the standard key
from the zero seed and signed messages with first byte 0–47 followed
by bytes 1–35. All paired outputs matched. The recovery benchmark used
`--recovery` on the same cores. For verification, each pair compared the
same valid case from `Tests/RunnerCorpus.jsonl` in two `--check` runs,
one per binary. We ran both orders on CPUs 10, 13, 16 and 25. Neither
of these two benchmarks includes JSON processing in the timed region.

### Scalar Keccak and address packing

The portable and native builds share the same four-round scalar function.
The native build lets LLVM use the host's rotate and AND-NOT instructions.
Both builds [pack address words](vendor/hashsig-tools/HashSigTools/Fast/Chain20.lean)
by converting to `UInt32` before extracting the four bytes. The
[proof](vendor/hashsig-tools/HashSigTools/Proof/Chain20.lean) covers arbitrary
natural numbers, including inputs above `2^32 − 1`. On the test host LLVM
emitted `bswap` for the conversion to big-endian byte order.

We alternated old and new native kernels in one process on each of CPUs
4, 14, 19 and 25 of a shared x86-64 host. Each CPU ran 80 timed pairs of
8,192 dependent calls after two warm-ups. Outputs matched after every batch.
The table reports median thread CPU time per call and the median of
`1 − new / old` across the 320 pairs. The previous native build tuned only
the parallel kernels and used natural-number shifts for addresses.

| Operation | Previous (ns) | Current (ns) | Paired reduction |
| --- | ---: | ---: | ---: |
| Scalar Keccak-f | 814 | 706 | 14.2% |
| Scalar WOTS chain step | 863 | 764 | 12.1% |

For full native verification we alternated the two `benchVerify-native`
binaries for six rounds on each of CPUs 3, 12, 21 and 29. Across six valid
fixtures the median of the 144 per-fixture timings fell from 699.5 to
668.0 µs. The median paired reduction was 3.7%. Load varied across cores.
On CPU 12 the median paired time rose by 3.4%, while the other three
cores saw reductions of 4.8–7.0%. All runs passed `--check`.

### WOTS leaf benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 23 .lake/build/bin/benchVerify --leaves
taskset -c 23 .lake/build/bin/benchVerify-native --leaves
```

The [benchmark](Runner/Benchmark.lean) checks all outputs against
individual generation. The two eight-leaf implementations run in
alternating order. The prepared version reuses all three address
templates. Checks include counts 0–16, reordered and repeated indices,
carries across the four index bytes, parallel chunks of nine, SHAKE
inputs of 135–137 bytes and a 17-byte public seed. The table shows median
microseconds for 32 leaves over 100 rounds after a warm-up.

| CPU | Build | Individual | Eight | Prepared eight |
| --- | --- | ---: | ---: | ---: |
| 10 | Native | 2,849 | 2,485 | 1,780 |
| 14 | Native | 3,417 | 3,275 | 2,258 |
| 31 | Native | 2,815 | 2,395 | 1,798 |
| 10 | Portable | 14,478 | 14,094 | 12,923 |
| 14 | Portable | 14,331 | 14,163 | 12,826 |
| 31 | Portable | 14,660 | 14,017 | 13,832 |

### Lower WOTS tree benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 11 .lake/build/bin/benchVerify --trees
taskset -c 11 .lake/build/bin/benchVerify-native --trees
```

The [benchmark](Runner/Benchmark.lean) checks both lower layers at all
32 leaf positions. It varies the tree address, alternates the order of
the two builders and checks the root and all five siblings outside the
timers. Separate tests check the packed input at the last eight 32-bit
indices with 32-, 95-, 96- and 97-byte seeds.

Wall-clock medians in milliseconds over 128 timed trees after a warm-up
on a shared AVX-512 host follow. The full builder creates each header
per leaf and stores all levels. The fused builder prepares all three
templates once and keeps only the requested siblings from the wide levels.

| CPU | Build | Full | Fused |
| --- | --- | ---: | ---: |
| 10 | Native | 2.45 | 1.90 |
| 14 | Native | 2.47 | 1.89 |
| 31 | Native | 2.49 | 1.93 |
| 10 | Portable | 10.76 | 10.23 |
| 14 | Portable | 10.99 | 10.41 |
| 31 | Portable | 10.71 | 10.33 |

For the warm-up tree, Lean counted 22,376 heartbeats for the full native
builder and 9,462 for the fused version. The earlier fused native runner
reused only the PRF input and counted 11,782. Heartbeats count allocation
events without weighting them by object size.

### FORS signing benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 24 .lake/build/bin/benchVerify --fors
taskset -c 24 .lake/build/bin/benchVerify-native --fors
```

The [benchmark](Runner/Benchmark.lean) checks every secret in 19 trees
against the continuous lane reader with 135-, 136- and 137-byte inputs.
It checks every opening in one 1,024-leaf tree plus index 1,024 against a
precomputed tree. It also checks complete FORS results against the reference
with fast hashes. After a warm-up, it alternates the full and fused signers
for 40 tree addresses and compares both outputs outside the timers.

Median time in milliseconds for 16 trees on a shared AVX-512 host follows.
The full version holds all secret streams and builds every Merkle level
as an array. The fused version is the current signer.

| CPU | Portable full | Portable fused | Native full | Native fused |
| --- | ---: | ---: | ---: | ---: |
| 8 | 24.61 | 23.71 | 8.05 | 7.28 |
| 20 | 24.23 | 23.55 | 8.06 | 7.04 |
| 28 | 27.04 | 24.64 | 8.27 | 7.40 |

For the warm-up address, Lean's heartbeat count fell from 159,668 to
129,832 native and from 155,588 to 125,752 portable. This counter tracks
allocation events. The process memory figures below include the runtime.

### Randomizer benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 28 .lake/build/bin/benchVerify --randomizer
taskset -c 28 .lake/build/bin/benchVerify-native --randomizer
```

The [benchmark](Runner/Benchmark.lean) uses the standard-profile signing
inputs below. After a warm-up it alternates the order of the scalar search
with fast hashes and the batched search. It compares each randomizer,
hypertree index and FORS index list outside the timers. The 96 messages
required 25,534 logical attempts through the first success in each search.
The batched path can evaluate additional candidates in the winning batch.

Median time per search in microseconds on the shared AVX-512 host
includes the final digest computation and excludes key preparation and
the starting randomizer calculation.

| CPU | Portable scalar | Portable batched | Native scalar | Native batched |
| --- | ---: | ---: | ---: | ---: |
| 19 | 5,487 | 228 | 5,941 | 121 |
| 28 | 4,970 | 175 | 5,420 | 113 |
| 31 | 4,820 | 183 | 5,067 | 125 |

### WOTS signing benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 25 .lake/build/bin/benchVerify --wots
taskset -c 25 .lake/build/bin/benchVerify-native --wots
```

The [benchmark](Runner/Benchmark.lean) uses a standard-profile key from a
zero seed and signs the integers 1 through 96 encoded as 18 big-endian
bytes at layer 0, tree 257, leaf 31. These disposable inputs exercise the
same WOTS key repeatedly for timing only. The counter search takes 166,651
logical trials in total. The benchmark alternates the scalar and batched
paths for generating chain values, including SHAKE and serialization, and
compares all 648 output bytes outside the timers. It also checks zero and
maximum digits, repeated lengths, short and long digit lists, unusual seed
lengths and SHAKE inputs of 135, 136 and 137 bytes.

Times below are medians in microseconds on the shared AVX-512 host.
The counter column times the current search. The values columns use
the same winning digits for both paths. Load varied between runs,
especially on CPU 13.

| CPU | Build | Counter | Scalar values | Batched values |
| --- | --- | ---: | ---: | ---: |
| 13 | Portable | 1,060 | 451 | 292 |
| 13 | Native | 469 | 769 | 261 |
| 16 | Portable | 991 | 395 | 269 |
| 16 | Native | 224 | 376 | 129 |
| 25 | Portable | 1,078 | 424 | 294 |
| 25 | Native | 249 | 402 | 143 |

### Key generation and signing benchmark

The benchmark prepares a standard-profile key from a zero seed. The first message
contains the 40 bytes 0 through 39. Each subsequent sample increments the first byte.

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native
PYTHONPATH=vendor/hashsig-tools/python taskset -c 25 python3 -m hashsig_tools.benchmark sphincs \
  --runner .lake/build/bin/fast-native --runs 24 --keygens 9 --leanvm .lake/libleanvm.so
```

We alternated the previous and current runners on CPUs 10, 14 and 31 of a
shared AVX-512 host. Both versions already fused the lower WOTS trees and
reused their SHAKE inputs. The current signer also reuses the chain and
compression headers. Key generation now shares all three templates across
batches. After a warm-up each runner generated 12 standard keys and signed
96 messages per CPU. Public keys and signatures matched byte for byte.

Times are pooled wall-clock medians in milliseconds. The last column
reports the median of the individual reductions for each matching input
and CPU, over 36 key generations or 288 signatures. The portable signing
difference was small relative to run-to-run variation.

| Operation | Build | Previous | Current | Median paired reduction |
| --- | --- | ---: | ---: | ---: |
| Standard key generation | Native | 84.20 | 62.68 | 24.60% |
| Signing | Native | 15.89 | 15.54 | 3.97% |
| Standard key generation | Portable | 361.78 | 347.78 | 6.31% |
| Signing | Portable | 55.90 | 55.47 | 0.97% |

In the earlier FORS memory check on CPU 12 we alternated seven fresh processes
per build and version. Each prepared one standard key and signed the first
eight messages. Median peak RSS from Linux `/proc/PID/status` (`VmHWM`)
fell from 72.4 to 70.5 MiB native and from 70.5 to 68.4 MiB portable.

In separate comparisons with leanVM 0.23.0, the public key and all 24
signatures matched byte for byte on both CPUs. The table shows medians
in milliseconds for nine key generations and 24 signatures per CPU.
Host load varied between runs. Compare implementations within each run.

| Operation | Lean native CPU 7 | leanVM CPU 7 | Lean native CPU 25 | leanVM CPU 25 |
| --- | ---: | ---: | ---: | ---: |
| Standard key generation | 60.2 | 70.3 | 56.3 | 78.0 |
| Signing | 13.9 | 83.3 | 15.7 | 83.8 |

Omit `--runner` to measure the portable build.
Use an available core and the leanVM library built above. Omit `--leanvm` for Lean
alone or pass `--runner PATH` to time an earlier binary. The Lean timings include a JSON
round trip to a warmed process. The script calls leanVM through its C ABI. These small
samples are indicative. The native verification benchmark below times Lean without JSON.

### Parallel standard key generation

The standard profile has 1,024 WOTS leaves. With `--parallel`, the
[key generator](Fast/Signing.lean) schedules 128 tasks, each covering
one eight-leaf batch. It joins them in index order before building and
retaining the Merkle levels. The [ordering proof](Proof/Fast/Parallel.lean)
and [key generation proof](Proof/Fast/Signing.lean) feed into
[`prepareUsing_eq_reviewed`](Statements/Implementation.lean). For either
schedule, every seed and every height, the public key and decoded secret
key, including all retained levels, agree with the reviewed scheme.

On Linux, build the runners as above and run

```sh
python3 scripts/bench_parallel.py --runs 32
python3 scripts/bench_parallel.py --runner fast --runs 9 --cores 1 4 8 16 32
```

The [benchmark](scripts/bench_parallel.py) pins the serial runner to one
CPU and gives the parallel runner the indicated CPU count and matching
`LEAN_NUM_THREADS`. Each pair uses the same disposable seed. After a
warm-up, the two persistent runners alternate order. Times are median
milliseconds per `prepare` including the JSON round trip. Speedup is the
median of the paired serial-to-parallel ratios. Outside the timer, the
script signs with each prepared key, compares both signatures and verifies
the result. All keys and signatures matched on the shared AVX-512 VM.

| CPUs | Native serial / parallel | Speedup | Portable serial / parallel | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 51.35 / 55.61 | 0.91× | 309.42 / 317.83 | 0.96× |
| 2 | 50.07 / 32.38 | 1.57× | — | — |
| 4 | 49.63 / 21.14 | 2.35× | 322.20 / 90.18 | 3.64× |
| 8 | 52.50 / 11.37 | 4.53× | 317.41 / 50.82 | 6.43× |
| 16 | 51.17 / 7.17 | 7.08× | 322.24 / 31.79 | 10.19× |
| 32 | 50.51 / 5.83 | 8.94× | 347.69 / 22.06 | 15.98× |

Use the default on one CPU. At four CPUs and above, the parallel runner
won every pair in both builds. A separate comparison with the previous
native binary gave 49.95 ms versus 5.37 ms at 32 CPUs over 32 pairs.

### Parallel signing

With `--parallel`, the [signer](Fast/Signing.lean) also runs as tasks: the
17 FORS trees as 17 tasks, and each lower hypertree layer as one task that
opens its tree from four tasks of eight leaves and then signs the root
below it with WOTS. The three WOTS signatures do not depend on each other,
because each signs a root that the openings already give. The runner starts
64 short tasks before reading requests, so the pool has idle workers when
the first signature arrives; without that, the tasks queued while one worker
is idle all run on it. [`parallel_sign_eq_reviewed`](Statements/Implementation.lean)
states that the result equals the reviewed scheme's signature for every key and
message. `check_runners.py --standard-signing` also checks the standard
signature under `--parallel`.

On the shared AVX-512 VM, `fast-native` signed a standard message in a median
of 10.4 ms serially on one CPU, 4.6 ms with `--parallel` on eight CPUs and
3.4 ms on 32 CPUs, including the JSON round trip; leanVM 0.25.0 signs in
12.8 ms on one core. On one CPU the parallel signer is slower than the serial
one (13.1 ms in process against about 8.2 ms), so the default stays serial.

### Verification benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 11 .lake/build/bin/benchVerify-native Tests/RunnerCorpus.jsonl --check
```

Use `lake build benchVerify` and `.lake/build/bin/benchVerify` for the portable build.
The benchmark warms each valid signature, reports the median of 60 full verifications, and
times the signature buffer, digest, FORS, WOTS, hypertree climbs, and root comparison separately.
The phase clocks instrument the same recovery functions as the fast runner. The
single-block column times the reference algorithm with fast hashes. The
`fast` column includes copying the input list. The `buffered` column times
`Fast.verifyBuffer` with the signature array prepared before timing. The
`--check` budget still applies to the full list path.

For a shorter comparison run `.lake/build/bin/benchVerify-native Tests/RunnerCorpus.jsonl --profile`.
It skips the scalar calibration and reference algorithm. Each case reports the
median of 200 buffered and 200 list verifications in nanoseconds after four warmups.
Separate phase measurements in microseconds report FORS compression within FORS,
and recovery and compression within WOTS. These nested times are already included in
the phase totals. Both modes check the recovered root.

#### Verification with 20-byte nodes

The [address reader](Fast/VerifyHeader.lean) packs the 20-byte seed and
14-byte address prefix into five lanes. The [proof](Proof/Fast/VerifyHeader.lean)
covers arbitrary indices, including high bits discarded by the byte encoder.
Both the address reader and the [compressor](Fast/VerifyCompression.lean)
retain general paths for unexpected sizes.

We compared the verifier at `a164246` with these changes using `--profile`.
The baseline contains the profiling change from `c942061`. We rotated
the binaries on CPUs 4, 16, 22 and 25 on a shared AVX-512 VM, one process
per CPU, with six valid fixtures per round. Each row gives the median of
the per-case medians in µs. The reduction is the median percentage change
paired by CPU, round and signature. The machine was busy during the run.

| Verification | Pairs | Baseline (µs) | Updated (µs) | Paired reduction |
| --- | ---: | ---: | ---: | ---: |
| Native buffer | 144 | 407.7 | 316.4 | 23.4% |
| Native list | 144 | 486.8 | 378.1 | 22.3% |
| Portable buffer | 96 | 1070.4 | 857.4 | 16.8% |
| Portable list | 96 | 1084.9 | 918.5 | 14.6% |

Across all three layers, native WOTS compression fell from 60 to 28 µs.
FORS compression fell from 39 to 5.5 µs. WOTS chain recovery remained
about 128 µs. On the same fixtures, leanVM bindings 0.26.0 took a median
820.7 µs through the C ABI with inputs prepared before timing. These
measurements exclude the JSON protocol and process startup.

In a separate run, valid JSON requests to the persistent native runner took
1,643 µs at `a164246`, 952 µs with buffered decoding and the new verifier
at `0ae75a2`, and 849 µs with the digit table. This includes IPC and parsing.
We rotated three warmed runners for 168 requests each per round, using the
same six signatures. Across four rounds on each of the four CPUs, the median
paired time reduction was 48.3% overall and 10.6% for the table alone.

#### Historical verification measurements with 18-byte nodes

The sections below describe the earlier 143-bit implementation. Their
parameters, layouts and timings do not apply to the current verifier.

##### Direct address packing and WOTS encoding

The verifier [packs the seed and address](Fast/VerifyHeader.lean) into
four lanes for the chain, tree and FORS hashes. The 64-bit tree index
crosses the boundary between the third and fourth lanes. The
[header proof](Proof/Fast/VerifyHeader.lean) checks that the result agrees
with the byte encoder for arbitrary indices, including truncation of
high bits. The compression functions reuse that layout with two zero
address words.

For each of the three WOTS encoding hashes, [verification](Fast/ViewVerify.lean)
keeps the message in its two full lanes and 16-bit tail. The four counter
bytes follow that tail in the same lane. The [encoding proof](Proof/Fast/ViewVerify.lean)
checks the full padded block against the byte-based hash. The benchmark's
`--recovery` checks exercise oversized addresses, high tree bits and
nonstandard seed and counter lengths in both builds.

We rotated the previous and updated native binaries and leanVM 0.23.0
on CPUs 4, 16, 22 and 25 of a shared AVX-512 host, pinning one process
to each core. We used five native rounds and three alternating portable
rounds, with all six valid verification fixtures in each round. The table
gives medians in µs over 120 native or 72 portable measurements. We
calculated each reduction on matching CPU, round and signature before
taking the median, so it can differ from the ratio of the two medians.

| Verification | Previous | Direct packing | Paired reduction |
| --- | ---: | ---: | ---: |
| Native list | 330.0 | 272.5 | 19.1% |
| Native buffer | 286.0 | 231.0 | 20.1% |
| Portable list | 779.5 | 722.5 | 8.5% |
| Portable buffer | 740.5 | 667.0 | 9.1% |

Across the three layers, native WOTS time fell from 174.0 to 135.5 µs
and path climbs from 33 to 23 µs. FORS fell from 62 to 57 µs. The leanVM
median was 622.0 µs through its C ABI with inputs prepared before timing.
Host load varied during the measurements.

##### Packed verification and direct path reads

The [digest reader](Fast/Digest.lean) extracts four ten-bit FORS indices
from each group of five bytes. Its [proof](Proof/Fast/Digest.lean) relates
all 16 indices to the specification's 160-bit integer. The
[compressor](Fast/VerifyCompression.lean) packs the 16 FORS roots into
three blocks and the 36 WOTS endpoints into six blocks, reusing the key
generator's WOTS layout. The [compression proof](Proof/Fast/VerifyCompression.lean)
covers both schedules and the fallback for unusual lengths.
The [verifier](Fast/ViewVerify.lean) reads WOTS nodes and path siblings
directly from signature spans. The [path proof](Proof/Fast/ViewVerify.lean)
relates the running child index and sibling offset to the indexed fold.

We timed all six valid verification fixtures on CPUs 4, 16, 22 and 25 of
a shared AVX-512 host, with one process pinned to each core. We rotated
the previous and updated native binaries with leanVM 0.23.0 over five
rounds, then alternated the portable builds over three rounds. Each time
below is the median in µs across 120 native or 72 portable measurements.
Reductions are medians paired by CPU, round and signature.

| Verification | Previous | Updated | Paired reduction |
| --- | ---: | ---: | ---: |
| Native list | 343.0 | 315.0 | 8.4% |
| Native buffer | 308.5 | 271.5 | 11.3% |
| Portable list | 723.0 | 685.0 | 4.7% |
| Portable buffer | 681.0 | 651.0 | 3.9% |

In the native phase measurements, the digest fell from 22 to 8 µs,
the three climbs from 43 to 32 µs, and WOTS from 174 to 167.5 µs.
FORS changed from 62 to 61 µs. The phase medians are timed separately.
The leanVM median was 564.1 µs including the Python C ABI call, with
inputs prepared before timing. These measurements exclude JSON and
process startup.

##### Earlier WOTS and FORS comparisons

To compare both WOTS schedules directly, run the following after building both binaries.

```sh
taskset -c 11 .lake/build/bin/benchVerify --recovery
taskset -c 11 .lake/build/bin/benchVerify-native --recovery
```

This check compares ordered endpoints with scalar recovery for lengths 0–44,
tied starts, missing digits and out-of-range digits. It then alternates the
two schedules for 100 timed rounds after warmup. Each round covers one layer
of 36 chains with 200 steps in total. Before the grouping change below, eight-way
recovery took 25–31% less time on four pinned cores in the AVX-512 build. Four-way recovery won on
all four cores in the portable build. CI runs both checks without a timing
threshold.

In an earlier native comparison, changing WOTS recovery from four to
eight lanes reduced the three-layer WOTS median from 327.5 to 222.0 µs
and the full verification median from 595.0 to 521.5 µs. The paired
reductions were 32.4% and 14.1% respectively.

#### FORS traversal and node reads

This earlier comparison kept the WOTS schedule fixed within each build.
The previous verifier built lists of sibling spans and climbed four FORS
paths at a time. The revised verifier read siblings by offset, walked eight
paths together and checked bounds once per node.

| Verifier | Full verification (µs) | FORS (µs) | Paired reduction in full time | Paired reduction in FORS time |
| --- | ---: | ---: | ---: | ---: |
| Previous native | 530.5 | 155.0 | — | — |
| After FORS changes, native | 424.0 | 63.0 | 19.9% | 58.5% |
| leanVM 0.23.0 | 578.2 | — | — | — |
| Previous portable | 888.0 | 232.5 | — | — |
| After FORS changes, portable | 796.0 | 148.0 | 11.0% | 35.9% |

We rotated the two native builds and leanVM over six rounds on each of
CPUs 4, 16, 22 and 25 on a shared AVX-512 host. The two portable builds
alternated over three rounds per CPU in a separate run. Times are medians
across the six valid signatures in `Tests/RunnerCorpus.jsonl`, giving 144
measurements per native build and 72 per portable build. Each full
measurement used four warmups and 60 timed calls. Lean phase measurements
used six warmups and 50 timed calls in a separate pass. Percentages are
medians of reductions paired by CPU, round and signature.

The leanVM measurement called `lpq_sphincs_verify` through Python `ctypes`
with the same input bytes. Full timings exclude JSON and process startup.
Native Lean took 27.0% less time than leanVM in the median paired comparison.
Load varied and the call boundaries differ, so treat this as a result for
this host and corpus. All Lean builds passed the unchanged `--check` budget
of three times the measured cost of 920 scalar permutations (`VERIFY` in `scripts/scheme.py`). Use an idle
pinned core for this check.

The `--fors` checks in both builds also test the verifier. They compare
the node reader with the list reader for 18 starting offsets and lengths
0–19, check recovery of 0–16 openings against scalar climbs, and recover
the root of each of 41 signed FORS samples outside the signing timers.
They also check the signature copy on 43 lengths, including every tail
length and inputs up to twice the expected size.

#### Single-pass input and WOTS grouping

We repeated the comparison above with the FORS changes in both builds.
The earlier build counted the signature bytes before copying them and
used two merge sorts for eight-way WOTS recovery. Both new builds use
the single-pass copy. Only the native AVX-512 build uses the 16 groups
and direct endpoint writes. Portable WOTS recovery still runs four ways.

| Run | Previous Lean (µs) | Lean list (µs) | Lean buffer (µs) | leanVM (µs) | Paired reduction for Lean list |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native during build | 451.0 | 374.5 | 328.0 | 625.7 | 16.4% |
| Native after build | 430.0 | 360.5 | 315.0 | 588.6 | 15.4% |
| Portable | 871.0 | 831.0 | 802.5 | — | 5.2% |

Each native run used the same six signatures, four pinned CPUs and six
rounds per CPU. We reversed the rotation for the second run. Across all
288 paired native measurements, the list verifier took 15.6% less time
than the prior build. The buffer preparation phase fell from 61 to 36 µs
and WOTS from 223.5 to 180 µs. Passing an existing byte array saved another
11.0% relative to the list entry point. The portable comparison used 72
pairs and varied more by core. The two Lean entry points ran in the same
process with the list timed first. As above, the leanVM numbers include
the Python C ABI call and exclude input preparation.

### Automated key generation

For the automated profile, the leaf-generation tasks each cover one contiguous height-12
subtree of the height-20 top tree. The signer joins their leaves in index order and then builds the
parent levels. The scheduled and manually dispatchable `Formal automated keygen` workflow uses two
Lean worker threads and compares the resulting public key with `Tests/AutomatedKeygen.jsonl`.
`scripts/make_fixtures.py automated` computes that fixture's public key with `evm/sphincs.py`,
independently of Lean. Replay
it with `LEAN_NUM_THREADS=2 python3 scripts/check_runners.py --fast-only --corpus Tests/AutomatedKeygen.jsonl`.

GitHub documents two vCPUs and 8 GB of RAM for private repositories using the standard Linux
`ubuntu-latest` runner. A local replay of the portable build took 218 seconds on two pinned CPUs,
with one Lean worker per CPU, and peaked at about 1.1 GB of memory. Hosted timing depends on the hardware. The
workflow retains its 30-minute timeout. [GitHub-hosted runner specifications](https://docs.github.com/en/actions/reference/runners/github-hosted-runners#standard-github-hosted-runners-for-private-repositories)

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
