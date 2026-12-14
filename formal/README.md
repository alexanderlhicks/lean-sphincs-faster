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

### Executable verification

[`Implementation.verify_eq_reviewed`](Statements/Implementation.lean) proves that the fast Lean
verifier agrees on every public key, message and signature with the oracle specification interpreted
over Keccak-f[1600]. The forward interpreter accepts any forward state function. The forward-only
query theorems for key generation, signing and verification are stated separately in `StatementsCheck.lean`.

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
lake build ref fast
lake env lean scripts/CheckReferenceImports.lean
lake env lean scripts/CheckFastImports.lean
python3 scripts/check_runners.py --corpus Tests/RunnerCorpus.jsonl
```

The binaries are `.lake/build/bin/ref` and `.lake/build/bin/fast`. Each accepts one JSON request per
line and emits one response with an `ok` or `error` field. Hex strings encode bytes. A prepared key
stays in the process that generated it. `sign` returns `null` when the scheme returns no signature.

| `op` | Request fields | `ok` value |
|---|---|---|
| `keccak` | `data` | 32-byte digest |
| `shake` | `data`, `size` (bytes) | Output bytes |
| `verify` | `pk`, `message`, `signature` | Boolean |
| `prepare` | `seed` (32 bytes), `profile` (`standard` or `automated`) | Object with `pk` and a numeric `key` |
| `sign` | `key`, `message` | Signature or `null` |

The checked-in corpus contains the audit's 95 concrete cases. The fast runner uses packed Keccak
and a specialized single-block Keccak-256 path. Key generation and signing both use the shared
reference algorithms with fast hashes in that runner.

Add `--python-mutations 600 --seed 829` to run a seeded comparison of all verifier cases and 600
bit mutations against `evm/sphincs.py` with the hash backends in `evm/gen.py` (requires PyCryptodome).
Add `--solidity` to compare the same Fast Lean responses through the typed Solidity ABI (requires
Foundry and solc 0.8.39). This mode includes the cases whose keys and messages fit that ABI.

In the pinned-core single-block experiment, four valid cases took 7.5–7.8 ms per verification. The
829-permutation floors were 0.70–0.73 ms for packed Lean and 0.296–0.299 ms for XKCP. The verifier
target remains twice the packed Lean floor on the same core. The gprof call graph attributed 600
of 808 short hashes to WOTS chain steps. List indexing fell below 1% in that profile, which puts
address encoding and short-hash input assembly ahead of signature slicing for the next measurement.

Parts of the Keccak and permutation models are adapted from leanVM's `formal/`.
