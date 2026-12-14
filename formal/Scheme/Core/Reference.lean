module

public import Scheme.Core.Shake

@[expose] public section

/-! # leanSPHINCS

The byte-level algorithms take Keccak-256 and SHAKE256 as parameters. The reference runner uses
these algorithms with Keccak-f[1600]. `Scheme/Spec.lean` instantiates them with oracle queries.
-/

namespace leanSphincs.Spec

abbrev Bytes := List UInt8
/-! ### Parameters -/

/-- The bytes of a hash value. -/
def N : Nat := 18
/-- The heights of the three layers of trees, the bottom layer first: 28 in all. -/
def LAYERS : List Nat := [5, 5, 18]
/-- FORS: `K` trees of height `A`. -/
def K : Nat := 16
def A : Nat := 10
/-- WOTS+C: `V` chains of `W` positions, digits of sum `T`. -/
def V : Nat := 36
def W : Nat := 16
def T : Nat := 340
/-- The bytes of a message. -/
def MSG_LEN : Nat := 36
/-- The bytes of a signature: 5,646. -/
def SIG : Nat := N + K * (A + 1) * N + (LAYERS.map fun h ↦ 4 + V * N + h * N).sum
/-- Each search of the signer (the randomizer and the counter of each of the three WOTS+C signatures)
stops after this many attempts. -/
def ATTEMPTS : Nat := 2 ^ 32

-- The default constructor-index generator installs a compiler override. Define the index below.
set_option genCtorIdx false in
/-- A pruning profile: the signer keeps the first `2^b` leaves of the top tree, an idea from Conduition
([hypertree pruning](https://github.com/conduition/hypertree-pruning-paper)). -/
inductive Profile where
  | standard
  | automated

def Profile.ctorIdx : Profile → Nat
  | .standard => 0
  | .automated => 1

deriving instance DecidableEq for Profile

def Profile.b : Profile → Nat
  | .standard => 10
  | .automated => 18

/-- The signatures a key may make. -/
def Profile.limit : Profile → Nat
  | .standard => 340_000
  | .automated => 32_610_000

def TAG : Bytes := "leanSPHINCS".toUTF8.toList
/-- The context of a message, 40 bytes: the parameter set. -/
def CONTEXT : Bytes := "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340".toUTF8.toList
/-- FIPS 205's framing of a message under a context: `0x00 ‖ len(CONTEXT) ‖ CONTEXT`. -/
def FRAME : Bytes := [0x00, 0x28] ++ CONTEXT

/-! ### Address types: 0 to 6 are FIPS 205's -/

def CHAIN : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6
def ENCODING : Nat := 7
def SURROGATE : Nat := 8
def KEYS : Nat := 9

/-- `x` on `width` bytes, big-endian. -/
def be (width x : Nat) : Bytes :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian. -/
def toNat (x : Bytes) : Nat := x.foldl (fun n byte ↦ 256 * n + byte.toNat) 0

/-- Split into consecutive chunks, keeping a final partial chunk. A zero width leaves a nonempty
list whole. -/
def chunks {α : Type} (xs : List α) (size : Nat) : List (List α) :=
  match xs, size with
  | [], _ => []
  | x :: rest, 0 => [x :: rest]
  | x :: rest, n + 1 => (x :: rest.take n) :: chunks (rest.drop n) (n + 1)
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The 22-byte compressed address of FIPS 205 (`ADRSc`, Section 11.2): layer (1 byte), tree (8),
type (1), then the key pair and two words (4 each), big-endian. -/
def adrs (layer tree typ : Nat) (keypair word2 word3 : Nat := 0) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

/-- `(tree, leaf)` of the index at a layer. -/
def position (index layer : Nat) : Nat × Nat :=
  let e := index / 2 ^ (LAYERS.take layer).sum
  (e / 2 ^ LAYERS.getD layer 0, e % 2 ^ LAYERS.getD layer 0)

/-! ### Secret keys -/

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, the profile,
the kept part of the top tree and the surrogates above it. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  b : Nat
  kept : List (List Bytes)
  surrogates : List Bytes

/-- Keccak-256 and SHAKE256 read to a length, as computations of a monad. -/
structure Hashes (m : Type → Type) where
  keccak256 : Bytes → m Bytes
  shake256 : Bytes → Nat → m Bytes

namespace Gen

variable {F : Type → Type} [Monad F] (H : Hashes F)

/-! ### Tweakable hashing and Merkle trees -/

def th (P address x : Bytes) : F Bytes :=
  (·.take N) <$> H.keccak256 (P ++ address ++ x)

/-- `count` secrets from one SHAKE256 call, `N` bytes each, in order. -/
def secrets (P S : Bytes) (count : Nat) (address : Bytes) : F (List Bytes) :=
  (chunks · N) <$> H.shake256 (P ++ address ++ S) (count * N)

/-- The levels of a tree of height `height`, leaves first; `node z i x` hashes the two children `x`
of node `i` at height `z`. -/
def merkle (node : Nat → Nat → Bytes → F Bytes) : (height : Nat) → List Bytes → F (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun i ↦
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      pure (levels ++ [high])

/-- The root from a leaf and its siblings. -/
def climb (node : Nat → Nat → Bytes → F Bytes) (value : Bytes) (index : Nat) (path : List Bytes) :
    F Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-! ### WOTS+C -/

def chain (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) : F Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ th H P (adrs layer tree CHAIN leaf i j) value) value

/-- The `V` digits of what a one-time key signs, 4 bits each, most significant first. -/
def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : F (List Nat) := do
  let h ← toNat <$> H.keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)
  pure ((List.range V).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

def wotsSecrets (P S : Bytes) (layer tree leaf : Nat) : F (List Bytes) :=
  secrets H P S V (adrs layer tree WOTS_PRF leaf)

def wotsPk (P S : Bytes) (layer tree leaf : Nat) : F Bytes := do
  let starts ← wotsSecrets H P S layer tree leaf
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain H P layer tree leaf i x 0 (W - 1)
  th H P (adrs layer tree WOTS_PK leaf) ends.flatten

/-- The least counter from `c` on whose digits sum to `T`, with the digits, in `attempts` tries. -/
def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) : (attempts c : Nat) → F (Option (Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, c => do
      let x ← digits H P layer tree leaf M (be 4 c)
      if x.sum = T then pure (some (c, x)) else wotsCounter P layer tree leaf M attempts (c + 1)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : F (Option Bytes) := do
  let some (c, x) ← wotsCounter H P layer tree leaf M ATTEMPTS 0 | pure none
  let starts ← wotsSecrets H P S layer tree leaf
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain H P layer tree leaf i start 0 (x.getD i 0)
  pure (some (be 4 c ++ values.flatten))

/-- Recover a WOTS public key using the supplied chain evaluation. -/
@[inline] def wotsPkFromSigWith
    (runChain : Bytes → Nat → Nat → Nat → Nat → Bytes → Nat → Nat → F Bytes)
    (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : F (Option Bytes) := do
  let x ← digits H P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then pure none else do
    let ends ← (chunks (sig.drop 4) N).zipIdx.mapM fun (value, i) ↦
      runChain P layer tree leaf i value (x.getD i 0) (W - 1)
    some <$> th H P (adrs layer tree WOTS_PK leaf) ends.flatten

def wotsPkFromSig (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : F (Option Bytes) :=
  wotsPkFromSigWith H (chain H) P layer tree leaf M sig

def treeNode (P : Bytes) (layer tree : Nat) : Nat → Nat → Bytes → F Bytes :=
  fun z i x ↦ th H P (adrs layer tree TREE 0 z i) x

/-! ### FORS -/

def forsNode (P : Bytes) (tree leaf c : Nat) : Nat → Nat → Bytes → F Bytes :=
  fun z i x ↦ th H P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

/-- The FORS key and its signature: tree `c` opens its secret `indices[c]`. -/
def forsSign (P S : Bytes) (tree leaf : Nat) (indices : List Nat) : F (Bytes × Bytes) := do
  let (roots, sig) ← indices.zipIdx.foldlM (fun (roots, sig) (s, c) ↦ do
    let node := forsNode H P tree leaf c
    let sk ← secrets H P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
    let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
    let levels ← merkle node A leaves
    let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    pure (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten)) (([] : Bytes), ([] : Bytes))
  let key ← th H P (adrs 0 tree FORS_ROOTS leaf) roots
  pure (key, sig)

/-- Recover the root of one FORS tree from its opening. -/
def forsOpeningRoot (P : Bytes) (tree leaf c s : Nat) (opening : Bytes) : F Bytes := do
  let node := forsNode H P tree leaf c
  let leafHash ← node 0 s (opening.take N)
  climb node leafHash s (chunks (opening.drop N) N)

@[inline] def forsPkFromSigWith
    (recoverOpening : Bytes → Nat → Nat → Nat → Nat → Bytes → F Bytes)
    (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) : F Bytes := do
  let roots ← (indices.zip (chunks sig ((A + 1) * N))).zipIdx.mapM fun ((s, opening), c) ↦
    recoverOpening P tree leaf c s opening
  th H P (adrs 0 tree FORS_ROOTS leaf) roots.flatten

def forsPkFromSig (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) : F Bytes :=
  forsPkFromSigWith H (forsOpeningRoot H) P tree leaf indices sig

/-! ### Message digest -/

/-- The leaf of the hypertree (28 bits, the bottom layer lowest) and the `K` FORS indices. -/
def digest (R P root m : Bytes) : F (Nat × List Nat) := do
  let d ← H.keccak256 (R ++ P ++ root ++ FRAME ++ m)
  let bits := toNat (d.take 20)
  let index := toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
  pure (index, (List.range K).map fun c ↦ bits / 2 ^ (160 - A * (c + 1)) % 2 ^ A)

/-! ### Key generation -/

/-- The key of the seed `S` whose signer keeps the first `2^b` leaves of the top tree: the nodes of
the rest of the top tree are replaced by surrogates, so `b` changes the public key `P ‖ root`. -/
def keygen (S : Bytes) (b : Nat) : F (Bytes × SecretKey) := do
  let o ← H.shake256 (TAG ++ List.replicate 6 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let node := treeNode H P 2 0
  let leaves ← (List.range (2 ^ b)).mapM fun j ↦ wotsPk H P S 2 0 j
  let kept ← merkle node b leaves
  let surrogates ← if b < 18 then secrets H P S (18 - b) (adrs 2 0 SURROGATE) else pure []
  let root ← surrogates.zipIdx.foldlM (fun root (surrogate, j) ↦ node (b + j + 1) 0 (root ++ surrogate))
    ((kept.getD b []).getD 0 [])
  pure (P ++ root, ⟨S, P, prf, root, b, kept, surrogates⟩)

/-! ### Signing -/

/-- The first randomizer from `R` on (big-endian, modulo `2^(8 N)`) whose index lands in the kept
leaves, with its index and FORS indices, in `attempts` tries. -/
def randomizer (sk : SecretKey) (m : Bytes) : (attempts R : Nat) → F (Option (Bytes × Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, R => do
      let (index, indices) ← digest H (be N R) sk.P sk.root m
      if (position index 2).2 < 2 ^ sk.b then pure (some (be N R, index, indices))
      else randomizer sk m attempts ((R + 1) % 2 ^ (8 * N))

/-- The signature of one layer (`M` is what its one-time key signs) and the root of its tree. -/
def signLayer (sk : SecretKey) (index layer : Nat) (M : Bytes) : F (Option (Bytes × Bytes)) := do
  let (tree, leaf) := position index layer
  let some wots ← wotsSign H sk.P sk.S layer tree leaf M | pure none
  if layer < 2 then
    -- a lower tree is rebuilt
    let height := LAYERS.getD layer 0
    let leaves ← (List.range (2 ^ height)).mapM fun j ↦ wotsPk H sk.P sk.S layer tree j
    let levels ← merkle (treeNode H sk.P layer tree) height leaves
    let path := (List.range height).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten, (levels.getD height []).getD 0 []))
  else
    let path := (List.range sk.b).map fun z ↦ (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten ++ sk.surrogates.flatten, sk.root))

def sign (sk : SecretKey) (m : Bytes) : F (Option Bytes) := do
  if m.length ≠ MSG_LEN then pure none else do
    let o ← H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)
    let some (R, index, indices) ← randomizer H sk m ATTEMPTS (toNat (o.take N)) | pure none
    let (tree, leaf) := position index 0
    let (M, fors) ← forsSign H sk.P sk.S tree leaf indices
    let some (sig0, M) ← signLayer H sk index 0 M | pure none
    let some (sig1, M) ← signLayer H sk index 1 M | pure none
    let some (sig2, _) ← signLayer H sk index 2 M | pure none
    pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

/-! ### Verification -/

/-- One layer of the verifier: the root that the layer's signature `sig` reaches from `M`. -/
@[inline] def verifyLayerWith
    (recoverWots : Bytes → Nat → Nat → Nat → Bytes → Bytes → F (Option Bytes))
    (climbTree : Bytes → Nat → Nat → Nat → Bytes → List Bytes → F Bytes)
    (P : Bytes) (index layer : Nat) (M sig : Bytes) : F (Option Bytes) := do
  let (tree, leaf) := position index layer
  let some pk ← recoverWots P layer tree leaf M (sig.take (4 + V * N)) | pure none
  some <$> climbTree P layer tree leaf pk (chunks (sig.drop (4 + V * N)) N)

def verifyLayer (P : Bytes) (index layer : Nat) (M sig : Bytes) : F (Option Bytes) :=
  verifyLayerWith (wotsPkFromSig H)
    (fun P layer tree leaf value path ↦ climb (treeNode H P layer tree) value leaf path)
    P index layer M sig

@[inline] def verifyWith (recoverLayer : Bytes → Nat → Nat → Bytes → Bytes → F (Option Bytes))
    (recoverFors : Bytes → Nat → Nat → List Nat → Bytes → F Bytes)
    (pk m sig : Bytes) : F Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) ← digest H (sig.take N) P root m
    let (tree, leaf) := position index 0
    let M ← recoverFors P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    let some M ← recoverLayer P index 0 M (s0.take (4 + V * N + 5 * N)) | pure false
    let s1 := s0.drop (4 + V * N + 5 * N)
    let some M ← recoverLayer P index 1 M (s1.take (4 + V * N + 5 * N)) | pure false
    let s2 := s1.drop (4 + V * N + 5 * N)
    let some M ← recoverLayer P index 2 M s2 | pure false
    pure (M == root)

def verify (pk m sig : Bytes) : F Bool :=
  verifyWith H (verifyLayer H) (forsPkFromSig H) pk m sig

end Gen


def concreteHashes : Hashes Id :=
  ⟨fun x => Keccak.digestBytes (Keccak.keccak256 x), fun x n => (Keccak.shake256 x n).toList⟩

end leanSphincs.Spec
