module

public import Fast.Parallel
public import Fast.Tree
public import Fast.Wots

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

def wotsLevels (P S : Bytes) (layer tree height : Nat) (parallel : Bool) : List (Array Node) :=
  let derive := wotsPkNode P S layer tree
  let indices := List.range (2 ^ height)
  let leaves := if parallel then parallelMap derive indices 4096 else indices.map derive
  merkleNodes (treeParent P layer tree) height leaves.toArray

def prepare (seed : Bytes) (height : Nat) : Bytes × PreparedKey := Id.run do
  let material ← hashes.shake256 (TAG ++ List.replicate 6 0 ++ be 1 height ++ adrs 0 0 KEYS ++ seed) (N + 32)
  let P := material.take N
  let prf := material.drop N
  let levels := wotsLevels P seed 2 0 height (height ≥ 18)
  let surrogates ← if height < 18 then Gen.secrets hashes P seed (18 - height) (adrs 2 0 SURROGATE)
    else pure []
  let root ← surrogates.zipIdx.foldlM (fun root (surrogate, i) ↦
    Gen.treeNode hashes P 2 0 (height + i + 1) 0 (root ++ surrogate)) (nodeAt levels height 0)
  let kept := (levels.map fun level ↦ level.map writeNode).toArray
  return (P ++ root, ⟨seed, P, prf, root, height, kept, surrogates⟩)

def forsSigningOpening (P : Bytes) (tree keypair c s : Nat) (header : FastKeccak.Packed)
    (secrets : List Bytes) : Bytes × Bytes :=
  let leaves := secrets.zipIdx.map fun x ↦ forsLeafWith header P tree keypair c x.2 x.1
  let levels := merkleNodes (fun z i ↦ parentHash header z (forsIndex c z i)) A leaves.toArray
  let path := (List.range A).map fun z ↦ nodeAt levels z ((s / 2 ^ z).xor 1)
  (nodeAt levels A 0, secrets.getD s [] ++ path.flatten)

def forsSigningStep (P : Bytes) (tree keypair : Nat) (header : FastKeccak.Packed)
    (derive : Nat → List Bytes) (acc : Bytes × Bytes) (entry : Nat × Nat) : Bytes × Bytes :=
  let (roots, sig) := acc
  let (s, c) := entry
  let opening := forsSigningOpening P tree keypair c s header (derive c)
  (roots ++ opening.1, sig ++ opening.2)

def forsSignWith (P : Bytes) (tree keypair : Nat) (indices : List Nat)
    (derive : Nat → Id (List Bytes)) : Bytes × Bytes :=
  let header := FastKeccak.singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
  let (roots, sig) := indices.zipIdx.foldl (forsSigningStep P tree keypair header derive) ([], [])
  (writeNode (hashNode (P ++ adrs 0 tree FORS_ROOTS keypair ++ roots)), sig)

def forsSign (P S : Bytes) (tree keypair : Nat) (indices : List Nat) : Bytes × Bytes :=
  if P.length ≠ N then Id.run (Gen.forsSign hashes P S tree keypair indices) else
    forsSignWith P tree keypair indices fun c ↦
      Gen.secrets hashes P S (2 ^ A) (adrs 0 tree FORS_PRF keypair 0 (c * 2 ^ A))

def signLower (key : SecretKey) (index layer : Nat) (message : Bytes) : Option (Bytes × Bytes) :=
  if key.P.length ≠ N ∨ 2 ≤ layer then Id.run (Gen.signLayer hashes key index layer message) else do
    let (tree, leaf) := position index layer
    let wots ← wotsSign key.P key.S layer tree leaf message
    let height := LAYERS.getD layer 0
    let levels := wotsLevels key.P key.S layer tree height false
    let path := (List.range height).map fun z ↦ nodeAt levels z ((leaf / 2 ^ z).xor 1)
    some (wots ++ path.flatten, nodeAt levels height 0)

def PreparedKey.topPath (key : PreparedKey) (leaf : Nat) : Bytes :=
  ((List.range key.b).map fun z ↦ (key.kept.getD z #[]).getD ((leaf / 2 ^ z).xor 1) []).flatten

/-- The key fields used by the randomizer and lower layers. -/
def PreparedKey.seedKey (key : PreparedKey) : SecretKey :=
  ⟨key.S, key.P, key.prf, key.root, key.b, [], []⟩

def signTop (key : PreparedKey) (index : Nat) (message : Bytes) : Option Bytes := do
  let (tree, leaf) := position index 2
  let wots ← wotsSign key.P key.S 2 tree leaf message
  some (wots ++ key.topPath leaf ++ key.surrogates.flatten)

def signPrepared (key : PreparedKey) (m : Bytes) : Option Bytes := Id.run do
  if m.length ≠ MSG_LEN then return none
  let seed := key.seedKey
  let o ← hashes.keccak256 (key.prf ++ key.P ++ FRAME ++ m)
  let some (R, index, indices) ← Gen.randomizer hashes seed m ATTEMPTS (toNat (o.take N)) | return none
  let (tree, leaf) := position index 0
  let (M, fors) := forsSign key.P key.S tree leaf indices
  let some (sig0, M) := signLower seed index 0 M | return none
  let some (sig1, M) := signLower seed index 1 M | return none
  let some sig2 := signTop key index M | return none
  return some (R ++ fors ++ sig0 ++ sig1 ++ sig2)

/-- Key generation and signing with the reference's key type. The runner keeps the prepared key
between requests instead. -/
def keygen (seed : Bytes) (height : Nat) : Bytes × SecretKey :=
  (prepare seed height).map id PreparedKey.toSecretKey

def sign (key : SecretKey) (m : Bytes) : Option Bytes :=
  signPrepared (PreparedKey.ofSecretKey key) m

end leanSphincs.Fast
