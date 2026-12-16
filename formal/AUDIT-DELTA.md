# What the audit of `28e21de` covers in this tree

The leanSPHINCS audits reviewed commit `28e21de`: the headline theorems (`Statements/`), the model
(`Model/`) and the scheme (`Scheme/`), with the proofs checked by Lean's kernel. This tree reorganized the
scheme into one readable reference and added a fast implementation. This note lists every change to the
reviewed folders and what checks each one, so a reader of the audit can tell what still holds without
reviewing the whole tree again.

## Summary

The audited theorems are about `Spec.scheme`. In this tree `Spec.scheme` has the same seed sampler, and
its key generation, signing and verification are proved equal to the audited definitions, query by
query (`Audit/Migration.lean`). The audited definitions are kept word for word in `Audit/Pin28e21de/`,
and `scripts/check_audit_copy.py` checks them against the pin's git blob IDs. `StatementsCheck.lean`
pins the theorem statements, these three equalities, and every parameter, domain string, address type
and encoder by value. The kernel checks all the proofs again in every build, and `AxiomsCheck.lean`
checks their axioms. So the audit's reading of what the headline theorems say carries over to this tree
unchanged. The audit's assurance about the proofs carries over to the extent that it rests on the kernel
check, which every build repeats.

## Changes to the reviewed folders

| Reviewed file at `28e21de` | In this tree | Checked by |
| --- | --- | --- |
| `Statements/Security.lean`, `Correctness.lean`, `Costs.lean`, `RandomPermutationModel.lean` | unchanged | `git diff 28e21de -- formal/Statements` shows only the new `Implementation.lean` |
| `StatementsCheck.lean` | the audited text plus new sections: implementation theorems, the audit equalities, values of the parameters and encoders | `git diff 28e21de -- formal/StatementsCheck.lean` shows additions only |
| `Model/RandomPermutationModel.lean` | `KeccakState` is an abbreviation of `leanSphincs.KeccakState`, the same type `Vector UInt64 25` | `example : Model.KeccakState = Vector UInt64 25 := rfl` in `StatementsCheck.lean` |
| Other `Model/` files | unchanged | `git diff 28e21de -- formal/Model` |
| `Scheme/Keccak.lean`, `Scheme/Shake.lean` | moved to `Scheme/Core/`, which imports only Lean's `Init`. SHAKE256 now flattens the squeezed blocks once (`readPrefix`) instead of once per byte | `Audit/Migration.lean`: `Keccak.keccak256With_eq` and `Keccak.shake256With_eq` (via `readPrefix_eq`) |
| `Scheme/Spec.lean` | the algorithms are in `Scheme/Core/Reference.lean`, written over any monad and any two hashes. `Scheme/Spec.lean` instantiates them with the permutation oracle | `Audit/Migration.lean`: `Spec.keygen_eq`, `Spec.sign_eq`, `Spec.verify_eq`, pinned in `StatementsCheck.lean` |
| Parameters, `TAG`, `CONTEXT`, `FRAME`, address types, `adrs`, `be`, `toNat`, `SecretKey`, `Profile` | moved to `Scheme/Core/Reference.lean` | pinned by value or by `#print` in `StatementsCheck.lean` |

`Proof/` changed where it referred to moved definitions, and gained the bridges to the fast
implementation. Every build checks it with the kernel, and `AxiomsCheck.lean` checks its axioms.

## The transition commit, and what this tree adds

Commit `75d7e6c` was the transition: it proved the new reference's *verification* equal to the audited
one (`ReferenceMigration.verify_migration`) before the duplicate was removed. It did not prove key
generation or signing equal, and `6bc206c` then removed the audited definitions. This tree closes that gap
with a durable check rather than a transition commit: the audited text is kept in `Audit/Pin28e21de/`,
which nothing else imports, and `Audit/Migration.lean` proves all three algorithms equal. The check stays
in the build, so a later edit to the reference that changes what it computes fails the build.

## What a reader of the audit should read anew

1. `Statements/Implementation.lean`. These are new claims, not covered by the audit: the fast runners
   agree with the specification on every input, and the specification only makes forward queries to the
   permutation.
2. The executable trust boundary. The theorems are about Lean definitions. The runners execute their
   compiled code, so they also trust Lean's compiler and runtime. The shared import policy
   (`vendor/hashsig-tools/HashSigTools/Runner/ImportPolicy.lean`) and the two
   import checks ensure that neither runner links an `@[extern]` or `@[implemented_by]` override, and that
   the reference runner links no `@[csimp]` substitution.
3. `Audit/Pin28e21de/` against `28e21de` (`scripts/check_audit_copy.py`, or `git diff` after undoing the
   namespace), and the statements of `Audit/Migration.lean` in `StatementsCheck.lean`.
4. Optionally, `Scheme/Core/Reference.lean`, the readable reference. The equalities above make reading it
   unnecessary for the audit's conclusions.

## Re-checking

```sh
cd formal
lake build                              # every proof, StatementsCheck, AxiomsCheck, Tests
python3 scripts/check_audit_copy.py     # Audit/Pin28e21de/ is the audited text
git diff 28e21de -- Statements Model StatementsCheck.lean
```

Still open: the independent kernel replays (nanoda, and other external checkers) of the audit pin, and
the same replays of this tree. On the audit's 94 GB shared host, nanoda needed over 80 GB, so the run
needs a larger or idle machine.
