module

public import Scheme.Core.Reference

@[expose] public section

namespace leanSphincs.Fast.Driver

open Spec

/-- The fast verifier's traversal, parameterized by its signature and node representations. -/
@[inline] def verifyDigest {F : Type → Type} [Monad F] {Signature Node : Type}
    (digest : Bytes → Bytes → Bytes → Bytes → F (Nat × List Nat))
    (size : Signature → Nat) (take drop : Signature → Nat → Signature) (toBytes : Signature → Bytes)
    (rootMatches : Node → Bytes → Bool)
    (layerRoot : Bytes → Nat → Nat → Node → Signature → F (Option Node))
    (forsRoot : Bytes → Nat → Nat → List Nat → Signature → F Node)
    (pk m : Bytes) (sig : Signature) : F Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ size sig ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) ← digest (toBytes (take sig N)) P root m
    let (tree, leaf) := position index 0
    let M ← forsRoot P tree leaf indices (take (drop sig N) (K * (A + 1) * N))
    let s0 := drop sig (N + K * (A + 1) * N)
    let some M ← layerRoot P index 0 M (take s0 (4 + V * N + 5 * N)) | pure false
    let s1 := drop s0 (4 + V * N + 5 * N)
    let some M ← layerRoot P index 1 M (take s1 (4 + V * N + 5 * N)) | pure false
    let s2 := drop s1 (4 + V * N + 5 * N)
    let some M ← layerRoot P index 2 M s2 | pure false
    pure (rootMatches M root)

@[inline] def verifyWith {F : Type → Type} [Monad F] {Signature Node : Type} (H : Hashes F)
    (size : Signature → Nat) (take drop : Signature → Nat → Signature) (toBytes : Signature → Bytes)
    (rootMatches : Node → Bytes → Bool)
    (layerRoot : Bytes → Nat → Nat → Node → Signature → F (Option Node))
    (forsRoot : Bytes → Nat → Nat → List Nat → Signature → F Node)
    (pk m : Bytes) (sig : Signature) : F Bool :=
  verifyDigest (Gen.digest H) size take drop toBytes rootMatches layerRoot forsRoot pk m sig

end leanSphincs.Fast.Driver
