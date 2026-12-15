# Maintaining the reference, the fast implementation and their checks

## What each check guarantees

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `lake build` | `Formal` workflow, every push and pull request | a proof breaks; `StatementsCheck.lean` finds a headline statement, an implementation or audit equality, a parameter, a domain string or an encoder that is not the pinned one; `AxiomsCheck.lean` finds an axiom beyond `propext`, `Classical.choice` and `Quot.sound`; a `Tests/` known answer differs |
| `scripts/CheckReferenceImports.lean`, `scripts/CheckFastImports.lean` | `Formal` | a runner imports a module outside its allowed graph, links an `@[extern]` or `@[implemented_by]` override (other than Lean's generated constructor index), or the reference runner links a `@[csimp]` substitution |
| `scripts/check_audit_copy.py` | `Formal` | `Audit/Pin28e21de/` is no longer the audited text |
| `scripts/check_runners.py` on `Tests/RunnerCorpus.jsonl` and `Tests/SigningSearches.jsonl` | `Formal` | either native runner gives a different answer, uses over 128 MiB, or takes over 1 s to start |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign`: nightly with the date as seed, by hand with any seed, and a short run on pull requests that change the campaign | fast Lean, the reference runner, `evm/sphincs.py` and leanVM bindings 0.23.0 disagree on a public key, a signature, a refusal or a verdict; or a verifier exit goes unreached |
| automated-profile key generation | `Formal automated keygen`, weekly | the fast runner's automated public key differs from the independent fixture |
| `scripts/worked_example.py --check` | `Formal automated keygen` | `WorkedExample.md` no longer matches the reference runner |
| `benchVerify --check` | by hand, on an idle core pinned with `taskset` | full verification exceeds three times the packed-permutation floor. Hosted runners are too noisy for it |
| Solidity comparison (`fuzz_verify.py --solidity`, `check_runners.py --solidity`) | by hand: needs Foundry and solc 0.8.39 | the EVM verifier disagrees on a typed-ABI case |

A green `Formal` run means the proofs, pins, guards and replays pass. It does not mean the throughput
gate or the Solidity comparison passed: run those by hand before a release.

## Rules

- **The reference defines the scheme.** `Scheme/Core/Reference.lean` stays first order and readable.
  Optimizations go in `Fast/` with a proof in `Proof/Fast/`. They never go in as hooks in the reference.
- **Changing what the reference computes is a protocol change.** `Audit/Migration.lean` and the value pins
  in `StatementsCheck.lean` fail on purpose. Update the pins and README in the same change, and say why in
  the commit message. Never edit `Audit/Pin28e21de/`: it is the audited text. A new audit gets a new
  `Audit/Pin<commit>/` copy.
- **Changing the reference without changing what it computes** (a clearer definition) must keep
  `Audit/Migration.lean` building, with its statements as pinned.
- **No unchecked overrides.** Do not use `@[extern]`, `@[implemented_by]` or `native_decide` anywhere
  either runner imports. `@[csimp]` is allowed only in `Fast/`, for same-type equalities with a proof.
- **Every runner operation has a pinned theorem.** A new operation in `Runner/Protocol.lean` gets an
  end-to-end equality in `Statements/Implementation.lean`, pinned in `StatementsCheck.lean`.
- **Every disagreement becomes a corpus case.** A campaign appends each mismatch, replayable, to
  `.lake/*-mismatches.jsonl`. Pass that file to `--replay`. Once the cause is understood, add the case
  to `Tests/RunnerCorpus.jsonl`.

## Common tasks

**Change the leanVM comparator version.** Update the release tag, archive name and SHA-256 in
`.github/workflows/formal-campaign.yml` and in the README's campaign command. Then run the campaign by
hand once.

**Add a parameter set.** Add it to `Scheme/Core/Reference.lean` next to the existing constants, with its
own `Profile` if it is a pruning variant. Then add value pins in `StatementsCheck.lean`, fixtures from
an independent implementation in `Tests/`, and campaign coverage. Without a new audit, the security
theorems do not cover it, and the README must say so.

**Keep the sibling repository in step.** `lean-xmss-faster` carries the same packed Keccak-f and its
proof, sponge, single-block and node code, import policy and runner session.
`python3 scripts/compare_shared.py <path to the other repository's formal/>` lists the shared files that
differ. A fix to one copy belongs in both.

## Ownership of the comparators

The campaign treats `evm/sphincs.py` and leanVM as independent implementations. `sphincs.py` is the
protocol authors' Python, so it is independent of the Lean code but not of the authors. leanVM bindings
0.23.0 are the release-matched Rust implementation, and its 32-byte-seed key is the standard profile's.
Neither implements the automated profile's key generation in reasonable time, so automated keys are
compared through their signatures (every verifier) and the weekly fixture.
