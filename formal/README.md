# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of LeanSPHINCS. |
| [`Model/`](Model) | The random permutation model, what a signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/Core/`](Scheme/Core) | The Init-only reference for leanSPHINCS, Keccak-f, Keccak-256 and SHAKE256. |
| [`Scheme/Spec.lean`](Scheme/Spec.lean) | The reference algorithms instantiated with the model's oracle hashes. |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `unforgeabilityStandardUsers` and `unforgeabilityAutomatedUsers` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random
  permutation model, at 143 bits. See below for nuances on the bit-security notion.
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
over Keccak-f[1600]. The forward interpreter accepts any forward state function. The forward-only
query theorems for key generation, signing and verification are stated separately in `StatementsCheck.lean`.
That file also pins the results of concrete key generation, signing, Keccak-256 and SHAKE256
against the reviewed oracle computations evaluated over Keccak-f[1600].

The audit reviewed `28e21de4740a7028094fc8ceb29faa6fbd8fcdd3`. The transition commit
`75d7e6cdc7ae0b7de1663dd656f682f2b20d5ad0` contains both sides of the migration, including
`Keccak.shake256With_migration`, the oracle specialization lemmas, and the composed verifier proof.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition is their *Definition 5*.

Our SUF-CMA proof uses their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the random permutation
oracle (`π` and `π⁻¹`), and also the 829 calls to `π` that are needed to verify the forgery (see `QueryKind`). In their
most conservative mode, `{q_H}`, our bound becomes `(q + 829) / 2^143`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanSphincs.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/`.

`python3 scripts/certificates.py regen` regenerates every certificate file in `Proof/Certificates/H28/`
(`B28` at 32,610,000 signatures, `B20` at 340,000 signatures including its tail heavy cover) and
`Proof/LifetimesH28.lean`, byte for byte, overwriting only the files it writes (requires Python 3.12 or later
and `numpy`; accepts `[ROOT]` and `--jobs N`).

## Native runners

```sh
lake build ref fast Runner.ImportPolicy
lake env lean scripts/CheckReferenceImports.lean
lake env lean scripts/CheckFastImports.lean
python3 scripts/check_runners.py --corpus Tests/RunnerCorpus.jsonl
```

The binaries are `.lake/build/bin/ref` and `.lake/build/bin/fast`. Each accepts one JSON request per
line and emits one response with an `ok` or `error` field. Hex strings encode bytes. A prepared key
stays in the process that generated it. `sign` returns `null` when the scheme returns no signature.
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

The checked-in corpus contains the audit's 95 concrete cases. The fast runner uses packed Keccak,
short-block absorption, and WOTS chain values stored in two 64-bit lanes and a 16-bit tail. The
chain's address template is prepared once. Each step fills in the final address word without
serializing the preceding step's digest. FORS and hypertree recovery share a packed parent hash
that inserts both children into the 76-byte input. FORS leaves use the same unary block as WOTS.
The reference spells out verification in first-order definitions. The fast driver uses one
signature byte buffer with fixed-offset views and carries packed nodes from FORS through the
three hypertree layers to the root comparison. WOTS recovery reads only the populated lanes of its
chain address template, uses shifts for digit extraction, and keeps the Keccak state packed across
compression blocks. Key generation and signing use the same packed chains and parent hashes.
Merkle construction stores packed nodes in arrays, and the prepared key retains byte encodings in
arrays for direct sibling lookup.

Add `--python-mutations 600 --seed 829` to run a seeded comparison of all verifier cases and 600
bit mutations against `evm/sphincs.py` with the hash backends in `evm/gen.py` (requires PyCryptodome).
Add `--solidity` to compare the same Fast Lean responses through the typed Solidity ABI (requires
Foundry and solc 0.8.39). This mode includes the cases whose keys and messages fit that ABI.

### Verification benchmark

```sh
lake build benchVerify
taskset -c 0 .lake/build/bin/benchVerify Tests/RunnerCorpus.jsonl
```

Run the benchmark on an idle core. It parses the corpus before timing, warms up each of its six
valid signatures, and reports the median of 20 verifications per signature. The baseline uses fast
hashes with the reference verification algorithm. The target is twice the measured time for 829 packed
Keccak-f permutations on the same core. Pass `--check` after the corpus filename to enforce the
target on every valid case. Run this gate in a separate pinned-core job on a dedicated machine or
an idle local core. The hosted `Formal` workflow runs the proofs, import guards, and corpus replay
with startup and memory limits. Its status covers those checks.

Before tuning WOTS, direct timings of the six valid cases put signature-buffer conversion at
48–65 µs, the digest at 22–23 µs, and hypertree climbs at 49–52 µs. WOTS took 1.33–1.40 ms.
A more detailed run assigned most of that time to chain recovery, followed by public-key
compression and digit extraction. The gprof call graph understates these totals because the
Lean runtime routines in that build lack caller edges. After tuning, the same phase benchmark put
WOTS at 1.19–1.21 ms, including 0.95–0.96 ms in chain recovery.

After the WOTS changes, the six medians in a pinned-core run were 1.56–1.81 ms. The packed Lean
floor was 0.698 ms and the native XKCP floor was 0.295–0.304 ms. The slowest median was 2.59×
the packed Lean floor and about 6.0–6.1× the XKCP floor. The 2× gate remains open at that floor.

### Automated key generation

For the automated profile, the leaf-generation tasks each cover one contiguous height-12
subtree. The signer joins their leaves in index order and then builds the parent levels. The
scheduled and manually dispatchable `Formal automated keygen` workflow uses four Lean worker
threads and compares the resulting public key with `Tests/AutomatedKeygen.jsonl`. That fixture
contains the seed and public key from the independent cleanroom automated keygen run. Replay
it with `LEAN_NUM_THREADS=4 python3 scripts/check_runners.py --fast-only --corpus Tests/AutomatedKeygen.jsonl`.

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
