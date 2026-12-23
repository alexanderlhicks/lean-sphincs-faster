module

public import Fast.Parallel
public import Fast.ForsTree
public import Fast.Search
public import Fast.LeafSource

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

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

/-- One eight-way leaf batch per standard task. Keep the larger chunks
for the automated profile to bound scheduling overhead. -/
def wotsChunkSize (height : Nat) : Nat :=
  if height = Profile.standard.b then 8 else 4096

def wotsLevels (P S : Bytes) (layer tree height : Nat) (parallel : Bool) : List (Array Node) :=
  let derive := LeafBatch.generateTree P S layer tree
  let indices := List.range (2 ^ height)
  let leaves := if parallel then parallelChunks derive indices (wotsChunkSize height) else derive indices
  merkleNodes (treeParentLevel P layer tree) height leaves.toArray

def prepareUsing (parallel : Bool) (seed : Bytes) (height : Nat) : Bytes × PreparedKey := Id.run do
  let material ← hashes.shake256 (TAG ++ List.replicate 8 0 ++ be 1 height ++ adrs 0 0 KEYS ++ seed) (N + 32)
  let P := material.take N
  let prf := material.drop N
  let levels := wotsLevels P seed 2 0 height parallel
  let surrogates ← if height < 20 then Gen.secrets hashes P seed (20 - height) (adrs 2 0 SURROGATE)
    else pure []
  let root ← surrogates.zipIdx.foldlM (fun root (surrogate, i) ↦
    Gen.treeNode hashes P 2 0 (height + i + 1) 0 (root ++ surrogate)) (nodeAt levels height 0)
  let kept := (levels.map fun level ↦ level.map writeNode).toArray
  return (P ++ root, ⟨seed, P, prf, root, height, kept, surrogates⟩)

def prepare (seed : Bytes) (height : Nat) : Bytes × PreparedKey :=
  prepareUsing (height ≥ 20) seed height

def forsParentLevel (header : Packed) (c z : Nat) : ParentLevel :=
  ⟨withHeight header z, c * 2 ^ (A - z)⟩

def forsSigningOpening (c s : Nat) (header : Packed) (groups : List (Four Node)) : Bytes × Bytes :=
  let level := forsParentLevel header c
  let pick := fun z ↦ (s / 2 ^ z).xor 1
  let input := some (withHeight header 0, c * 2 ^ A)
  let (root, path) := Fors.treeOpening level pick input groups
  (root, Fors.secret groups s ++ path)

def forsEntry (header : Packed) (entry : Fors.Material) : Bytes × Bytes :=
  let ((s, c), groups) := entry
  forsSigningOpening c s header groups

/-- Append one opening to the accumulated roots and signature. -/
def forsSigningStep (header : Packed) (acc : Bytes × Bytes) (entry : Fors.Material) :
    Bytes × Bytes :=
  let opening := forsEntry header entry
  (acc.1 ++ opening.1, acc.2 ++ opening.2)

/-- Collect the openings in order and concatenate each component once. -/
def forsOpenings (header : Packed) (input : Nat → Bytes) (xs : List Fors.Entry) : Bytes × Bytes :=
  let openings := Fors.mapDerived (forsEntry header) input xs
  ((openings.map Prod.fst).flatten, (openings.map Prod.snd).flatten)

def forsSignWith (P : Bytes) (tree keypair : Nat) (indices : List Nat)
    (input : Nat → Bytes) : Bytes × Bytes :=
  let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
  let (roots, sig) := forsOpenings header input indices.zipIdx
  (writeNode (hashNode (P ++ adrs 0 tree FORS_ROOTS keypair ++ roots)), sig)

def forsSign (P S : Bytes) (tree keypair : Nat) (indices : List Nat) : Bytes × Bytes :=
  if P.length ≠ N then Id.run (Gen.forsSign hashes P S tree keypair indices) else
    forsSignWith P tree keypair indices fun c ↦
      P ++ adrs 0 tree FORS_PRF keypair 0 (c * 2 ^ A) ++ S

def saveSibling (_ : List Node) (sibling : Option Node) (tail : Bytes × Bytes) : Bytes × Bytes :=
  (tail.1, (sibling.map writeNode).getD [] ++ tail.2)

/-- Both lower WOTS trees have height five. Hash 16 children per batch
until just eight nodes remain, keeping one sibling per level. -/
def wotsOpening (P S : Bytes) (layer tree leaf : Nat) : Bytes × Bytes :=
  let level := treeParentLevel P layer tree
  let pick := fun z ↦ (leaf / 2 ^ z).xor 1
  Tree8.build false (fun z ↦ (level z).block) pick saveSibling
    (Fors.opening (fun k ↦ level (k + 2)) (fun k ↦ pick (k + 2)) 3)
    2 0 (LeafBatch.treeSource P S layer tree 0)

def signLower (key : SecretKey) (index layer : Nat) (message : Bytes) : Option (Bytes × Bytes) :=
  if key.P.length ≠ N ∨ 2 ≤ layer then Id.run (Gen.signLayer hashes key index layer message) else do
    let (tree, leaf) := position index layer
    let wots ← wotsSign key.P key.S layer tree leaf message
    let opening := wotsOpening key.P key.S layer tree leaf
    some (wots ++ opening.2, opening.1)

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
  let some (R, index, indices) ← randomizer seed m ATTEMPTS (toNat (o.take N)) | return none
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
