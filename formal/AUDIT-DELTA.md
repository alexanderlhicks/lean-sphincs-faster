# What the audit pin `da3cf13` covers in this tree

The upstream audit scope ([`audit/audit-scope.md`](../audit/audit-scope.md)) covers the 160-bit
leanSPHINCS at upstream commit `da3cf13`: the headline theorems (`Statements/`), the model (`Model/`)
and the scheme (`Scheme/`), with the proofs checked by Lean's kernel. This tree reorganized the scheme
into one readable reference and added a fast implementation. This note lists every change to the
pinned folders and what checks each one, so a reader of the audit can tell what still holds without
reviewing the whole tree again.

An earlier audit reviewed the 143-bit scheme at `28e21de`. When this tree moved to the 160-bit
parameters, `da3cf13` replaced that pin and the 143-bit copy was removed.

## Summary

The audited theorems are about `Spec.scheme`. In this tree `Spec.scheme` has the same seed sampler, and
its key generation, signing and verification are proved equal to the pinned definitions, query by
query (`Audit/Migration.lean`). The pinned definitions are kept word for word in `Audit/Pinda3cf13/`,
and `scripts/check_audit_copy.py` checks them against the pin's git blob IDs. `StatementsCheck.lean`
pins the theorem statements, these three equalities, and every parameter, domain string, address type
and encoder by value. The kernel checks all the proofs again in every build, and `AxiomsCheck.lean`
checks their axioms. So the audit's reading of what the headline theorems say carries over to this tree
unchanged. The audit's assurance about the proofs carries over to the extent that it rests on the kernel
check, which every build repeats.

## Changes to the pinned folders

| File at `da3cf13` | In this tree | Checked by |
| --- | --- | --- |
| `Statements/` | unchanged | `git diff da3cf13 -- formal/Statements` shows only the new `Implementation.lean` |
| `StatementsCheck.lean` | the pinned text plus new sections: implementation theorems, the audit equalities, values of the parameters and encoders | `git diff da3cf13 -- formal/StatementsCheck.lean` shows additions, apart from the `#print leanSphincs.Model.KeccakState` block, which changes with the abbreviation in the next row |
| `Model/RandomPermutationModel.lean` | `KeccakState` is an abbreviation of `leanSphincs.KeccakState`, the same type `Vector UInt64 25` | `example : Model.KeccakState = Vector UInt64 25 := rfl` in `StatementsCheck.lean` |
| Other `Model/` files | unchanged | `git diff da3cf13 -- formal/Model` |
| `Scheme/Keccak.lean`, `Scheme/Shake.lean` | moved to `Scheme/Core/`, which imports only Lean's `Init`. SHAKE256 now flattens the squeezed blocks once (`readPrefix`) instead of once per byte | `Audit/Migration.lean`: `Keccak.keccak256With_eq` and `Keccak.shake256With_eq` (via `readPrefix_eq`) |
| `Scheme/Spec.lean` | the algorithms are in `Scheme/Core/Reference.lean`, written over any monad and any two hashes. `Scheme/Spec.lean` instantiates them with the permutation oracle | `Audit/Migration.lean`: `Spec.keygen_eq`, `Spec.sign_eq`, `Spec.verify_eq`, pinned in `StatementsCheck.lean` |
| Parameters, `TAG`, `CONTEXT`, `FRAME`, address types, `adrs`, `be`, `toNat`, `SecretKey`, `Profile` | moved to `Scheme/Core/Reference.lean` | pinned by value or by `#print` in `StatementsCheck.lean` |

`Proof/` changed where it referred to moved definitions, and gained the bridges to the fast
implementation. The edits to upstream proof files are small:

- `Proof/Spec/Twin.lean` is gone. `Scheme/Core/Reference.lean` takes the place of its byte-level twin
  of the algorithms, and the nine files that imported it import `Scheme.Spec` instead.
- Proofs that unfold `shake256With` add `readPrefix_eq`. Proofs about the reference's `chunks` first
  rewrite it to `toChunks` with `chunks_eq_toChunks`. These edits are in `Proof/Spec/`,
  `Proof/Transfer/`, `Proof/Rpm/Correctness.lean`, `Proof/Quantum/InputCap/Agree.lean` and
  `Proof/Quantum/Layout/Block.lean`.

Every build checks `Proof/` with the kernel, and `AxiomsCheck.lean` checks its axioms.

## How the pinned copy is checked

In the 143-bit history, the upstream transition commit `75d7e6c` proved the new reference's
*verification* equal to the old one before the duplicate was removed. It did not cover key generation
or signing. This tree uses a durable check instead. The pinned text is kept in `Audit/Pinda3cf13/`,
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
3. `Audit/Pinda3cf13/` against `da3cf13` (`scripts/check_audit_copy.py`, or `git diff` after undoing the
   namespace), and the statements of `Audit/Migration.lean` in `StatementsCheck.lean`.
4. Optionally, `Scheme/Core/Reference.lean`, the readable reference. The equalities above make reading it
   unnecessary for the audit's conclusions.

## Re-checking

```sh
cd formal
lake build                              # every proof, StatementsCheck, AxiomsCheck, Tests
python3 scripts/check_audit_copy.py     # Audit/Pinda3cf13/ is the pinned text
git diff da3cf13 -- Statements Model StatementsCheck.lean
```

Still open: independent kernel replays (nanoda and other external checkers) of the audit pin and of this
tree. For the 143-bit tree on a 94 GB shared host, nanoda needed over 80 GB, so the run needs a larger
or idle machine.
