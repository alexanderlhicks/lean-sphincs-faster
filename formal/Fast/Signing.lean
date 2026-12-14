module

public import Fast.Hashes

@[expose] public section

namespace leanSphincs.Fast

open Spec

/-- The signer keeps each retained tree level in an array for direct sibling lookup. -/
structure PreparedKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  b : Nat
  kept : Array (Array Bytes)
  surrogates : List Bytes

def PreparedKey.ofSecretKey (key : SecretKey) : PreparedKey :=
  ⟨key.S, key.P, key.prf, key.root, key.b, (key.kept.map List.toArray).toArray, key.surrogates⟩

def PreparedKey.toSecretKey (key : PreparedKey) : SecretKey :=
  ⟨key.S, key.P, key.prf, key.root, key.b, key.kept.toList.map Array.toList, key.surrogates⟩

/-- Key generation currently shares the fast hashes with the verifier. -/
def prepare (seed : Bytes) (height : Nat) : Bytes × PreparedKey :=
  let (pk, key) := Id.run (Gen.keygen hashes seed height)
  (pk, .ofSecretKey key)

def PreparedKey.topPath (key : PreparedKey) (leaf : Nat) : Bytes :=
  ((List.range key.b).map fun z ↦ (key.kept.getD z #[]).getD ((leaf / 2 ^ z).xor 1) []).flatten

/-- The key fields used by the randomizer and lower layers. -/
def PreparedKey.seedKey (key : PreparedKey) : SecretKey :=
  ⟨key.S, key.P, key.prf, key.root, key.b, [], []⟩

def signTop (key : PreparedKey) (index : Nat) (message : Bytes) : Option Bytes := do
  let (tree, leaf) := position index 2
  let wots ← Id.run (Gen.wotsSign hashes key.P key.S 2 tree leaf message)
  some (wots ++ key.topPath leaf ++ key.surrogates.flatten)

def signPrepared (key : PreparedKey) (m : Bytes) : Option Bytes := Id.run do
  if m.length ≠ MSG_LEN then return none
  let seed := key.seedKey
  let o ← hashes.keccak256 (key.prf ++ key.P ++ FRAME ++ m)
  let some (R, index, indices) ← Gen.randomizer hashes seed m ATTEMPTS (toNat (o.take N)) | return none
  let (tree, leaf) := position index 0
  let (M, fors) ← Gen.forsSign hashes key.P key.S tree leaf indices
  let some (sig0, M) ← Gen.signLayer hashes seed index 0 M | return none
  let some (sig1, M) ← Gen.signLayer hashes seed index 1 M | return none
  let some sig2 := signTop key index M | return none
  return some (R ++ fors ++ sig0 ++ sig1 ++ sig2)

end leanSphincs.Fast
