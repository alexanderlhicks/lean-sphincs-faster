# Maintaining the reference, the fast implementation and their checks

## What each check guarantees

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `lake build` | `Formal` workflow, every push and pull request | a proof breaks; `StatementsCheck.lean` finds a headline statement, an implementation or audit equality, a parameter, a domain string or an encoder that is not the pinned one; `AxiomsCheck.lean` finds an axiom beyond `propext`, `Classical.choice` and `Quot.sound`; a `Tests/` known answer differs |
| `scripts/CheckReferenceImports.lean`, `scripts/CheckFastImports.lean`, using the policy in `vendor/hashsig-tools/HashSigTools/Runner/ImportPolicy.lean` | `Formal` | a runner imports a module outside its allowed graph, links an `@[extern]` or `@[implemented_by]` override (other than Lean's generated constructor index), or the reference runner links a `@[csimp]` substitution |
| `Tests/ReferenceRunnerCalls.lean`, `Tests/FastRunnerCalls.lean`, `Tests/Csimp.lean` | `Formal` (`lake build`) | a runner's compiled code reaches the other runner's Keccak permutation, or an `@[csimp]` substitution in `Fast/Csimp.lean` does not take effect or no longer replaces the reference expression it names |
| `python3 -m hashsig_tools.linkcheck ref fast fast-native` | `Formal` | an executable contains a symbol defined by an archive outside the Lean toolchain |
| `scripts/check_audit_copy.py` | `Formal` | `Audit/Pinda3cf13/` is no longer the text at the audit pin |
| `scripts/check_runners.py` on `Tests/RunnerCorpus.jsonl` and `Tests/SigningSearches.jsonl` | `Formal` | either native runner gives a different answer, uses over 128 MiB, or takes over 1 s to start. With `--standard-signing`, the fast runner also prepares the standard-profile key from `Tests/Spec.lean`, serially and with `--parallel` (which also signs with `signParallel`), and must reproduce its signature byte for byte in both; the whole corpus is then replayed with `--parallel` |
| `Tests/Hex.lean`, `scripts/check_verify_protocol.py` | `Formal` | the proof of agreement on parsed verification requests fails, or a compiled fast runner disagrees with the reference on a protocol fixture |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign`: nightly with the date as seed, by hand with any seed, and a short run on pull requests that change the campaign | fast Lean, the reference runner, `evm/sphincs.py` and leanVM bindings 0.25.0 disagree on a public key, a signature, a refusal or a verdict; or a verifier exit goes unreached |
| automated-profile key generation | `Formal automated keygen`, weekly | the fast runner's automated public key differs from the independent fixture |
| `scripts/worked_example.py --check` | `Formal automated keygen` | `WorkedExample.md` no longer matches the reference runner |
| `benchVerify --trees` and `benchVerify-native --trees` | `Formal` | the lower-tree opening differs from the complete Merkle levels |
| `benchVerify --leaves` and `benchVerify-native --leaves` | `Formal` | WOTS leaf generation in groups of eight, serially or in parallel chunks, differs from leaf-by-leaf generation |
| `benchVerify --fors` and `benchVerify-native --fors` | `Formal` | `Fast.forsSign` differs from the reference `Gen.forsSign` on 17 selected indices or on an out-of-range index, its SHAKE secret streams differ, an opening of one tree differs from a precomputed tree for any of the 1,024 leaves or index 1,024, or the fused signer differs from the array-based one on any of 40 tree addresses; or FORS verification's node reader, batched roots or recomputed root disagree with the scalar reader, single-opening roots or the signer |
| `benchVerify --recovery` and `benchVerify-native --recovery` | `Formal` | four- or eight-way WOTS recovery differs from chain-by-chain recovery, or the packed address header or WOTS encoding hash differs from the byte-wise one |
| `benchVerify --wots` and `benchVerify-native --wots` | `Formal` | batched WOTS signing values differ from scalar chain stepping, or a counter-search result does not meet the digit-sum target |
| `benchVerify --randomizer` and `benchVerify-native --randomizer` | `Formal` | `Fast.randomizer` differs from `Gen.randomizer` on 97 standard-key messages |
| `benchVerify --check` | by hand, on an idle core pinned with `taskset` | full verification exceeds three times the packed-permutation floor. Hosted runners are too noisy for it |
| Solidity comparison (`fuzz_verify.py --solidity`, `check_runners.py --solidity`) | by hand: needs Foundry and solc 0.8.39 | the Geas EVM verifier in `evm/bytecode/` disagrees with the fast runner |

A green `Formal` run means the proofs, pins, guards and replays pass. It does not mean the throughput
gate or the Solidity comparison passed: run those by hand before a release.

## Rules

- **The reference defines the scheme.** `Scheme/Core/Reference.lean` stays first order and readable.
  Optimizations go in `Fast/` with a proof in `Proof/Fast/`. They never go in as hooks in the reference.
- **Changing what the reference computes is a protocol change.** `Audit/Migration.lean` and the value pins
  in `StatementsCheck.lean` fail on purpose. Update the pins and README in the same change, and say why in
  the commit message. Never edit `Audit/Pinda3cf13/`: it is the text at the audit pin. A new audit gets a new
  `Audit/Pin<commit>/` copy.
- **Changing the reference without changing what it computes** (a clearer definition) must keep
  `Audit/Migration.lean` building, with its statements as pinned.
- **No unchecked overrides.** Do not use `@[extern]`, `@[implemented_by]` or `native_decide` anywhere
  either runner imports. `@[csimp]` is allowed only in `Fast/Csimp.lean`,
  which neither runner imports, for same-type equalities with a proof.
- **Build-time switches stay opaque.** A Lean option that the CPU-specific build sets, such as
  `hashsig.eightChains`, may reach code only through an `opaque` constant, and every proof about
  code that reads it must hold for each value. Only `hashsig_tools.native` sets such options, and
  the Fast README must name each module it re-elaborates.
- **Every runner operation has a pinned theorem.** A new operation in `Runner/Protocol.lean` gets an
  end-to-end equality in `Statements/Implementation.lean`, pinned in `StatementsCheck.lean`. List it in `Fast/README.md`.
  If the reference has a function of the same type, add a `@[csimp]` theorem to `Fast/Csimp.lean`
  and a probe to `Tests/Csimp.lean`.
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

**Change shared code.** The packed Keccak-f and its proof, the sponges, the runner protocol and import
policy, and the Python runner session, campaign and benchmark helpers live in
[`lean-hashsig-tools`](https://github.com/alexanderlhicks/lean-hashsig-tools). This repository and
`lean-xmss-faster` carry the same pinned copy in `vendor/hashsig-tools`, and `UPSTREAM_REVISION` there names
its commit. Never edit the copy. Change `lean-hashsig-tools` first. Then, from a checkout of it, install
the same commit in both repositories with `python3 scripts/vendor.py <repository>/formal --rev COMMIT`.
Build, run the import checks and replay the corpora in both before committing.
`python3 scripts/vendor.py <repository>/formal --check` reports a copy that differs from its pin.

**Regenerate the leaf schedule.** [Fast/Leaf8Layout.lean](Fast/Leaf8Layout.lean) is generated. After a
change to the shared generator or to the number of chains, run
`PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.leaf8_layout --chains 40 --namespace leanSphincs.Fast.LeafBatch Fast/Leaf8Layout.lean`
in `formal/` and rebuild `Proof.Fast.LeafBatch`, whose kernel check covers the new schedule.

**Add a scheme implementation.** A new repository vendors the same copy and follows the same layout:

- a readable reference in `Scheme/Core/`;
- a fast implementation in `Fast/`, with its equality proofs in `Proof/Fast/`;
- runners that speak `HashSigTools.Runner.Protocol`;
- import checks that call `HashSigTools.Runner.ImportPolicy`;
- a `Fast/README.md` listing each runner operation's equality, a `Fast/Csimp.lean` that states them as `@[csimp]` theorems, and the compiled-call tests in `Tests/`;
- a campaign built on `hashsig_tools.campaign` that supplies the scheme's mutations, exit labels and
  comparators.

## Ownership of the comparators

The campaign treats `evm/sphincs.py` and leanVM as independent implementations. `sphincs.py` is the
protocol authors' Python, so it is independent of the Lean code but not of the authors. leanVM bindings
0.25.0 (commit `9e2be15`) are the Rust implementation of the 160-bit specification, and its 32-byte-seed
key is the standard profile's. Neither computes the automated profile's key generation in campaign time,
so automated keys are compared through their signatures (every verifier) and the weekly fixture, whose
public key `scripts/make_fixtures.py automated` computes once with `sphincs.py`.
