module

public import Init

@[expose] public section

namespace leanSphincs.Reference

/-! The readable byte-level scheme. The hashes are parameters so the same algorithms can run
with concrete Keccak-f or with oracle queries. -/

abbrev KeccakState := Vector UInt64 25
namespace Keccak
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of each lane, by index `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane permutation: where lane `i = x + 5y` lands. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-! ### Keccak-f[1600] -/

def lane (a : KeccakState) (i : Nat) : UInt64 := a.toArray.getD i 0

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- A round's linear part: θ, then ρ and π (`b[keccakPi i] = rot a[i] keccakRho[i]`). -/
def linear (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  -- θ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  -- ρ and π
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

/-- One round of Keccak-f[1600] with the round constant `rc`: the linear part, then χ and ι. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let b := linear a
  -- χ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  -- ι
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

def keccakF1600 (a : KeccakState) : KeccakState := keccakRC.foldl round a

/-- A Keccak-256 digest: its 32 bytes as four little-endian 64-bit words. -/
abbrev Digest256 := Vector UInt64 4

/-! ### Keccak-256 -/

/-- The rate: a block is 136 bytes, 17 lanes. -/
def rate : Nat := 136

def padFirst : UInt8 := 0x01

def padLast : UInt8 := 0x80

def littleEndianLane (bytes : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k ↦ acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<<
      (8 * k).toUInt64)) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def absorbBlockWith (state : KeccakState) (block : List UInt8) : m KeccakState :=
  π (Vector.ofFn fun i ↦
    if i.val < 17 then lane state i ^^^ littleEndianLane block i else lane state i)

/-- The last block: the remaining 0 to 135 bytes, the padding's first byte `first`, zeros, and
`padLast` XORed into the last byte. -/
def padBlock (first : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ first)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of 136 bytes, then the padded
last block. -/
def absorbWith (first : UInt8) : (wholeBlockCount : Nat) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock first data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith first wholeBlockCount state (data.drop rate)

def keccak256With (data : List UInt8) : m Digest256 := do
  let state ← absorbWith π padFirst (data.length / rate) (Vector.replicate 25 0) data
  pure #v[lane state 0, lane state 1, lane state 2, lane state 3]

end With

def keccak256 (data : List UInt8) : Digest256 :=
  Id.run (keccak256With (fun s ↦ pure (keccakF1600 s)) data)

/-! ### Bytes of words and digests -/

def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

def digestBytes (digest : Digest256) : List UInt8 := digest.toList.flatMap wordBytes


def shakePadFirst : UInt8 := 0x1F

/-- The rate of a state, its first 136 bytes: byte `8i + k` is byte `k` of lane `i`. -/
def rateBytes (state : KeccakState) : Vector UInt8 136 :=
  Vector.ofFn fun j : Fin 136 ↦ (wordBytes (Keccak.lane state (j.val / 8))).getD (j.val % 8) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Squeezing: the rate of the state, then `more` times the permutation and the rate of the new
state. -/
def squeezeWith : (more : Nat) → KeccakState → m (List (Vector UInt8 136))
  | 0, state => pure [rateBytes state]
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeWith more next
    pure (rateBytes state :: rest)

/-- Take the requested prefix, retaining the zero-default semantics for short input. -/
def readPrefix (n : Nat) (bytes : List UInt8) : Vector UInt8 n :=
  ⟨((bytes.take n).rightpad n 0).toArray, by
    simp only [List.size_toArray, List.rightpad, List.length_append, List.length_replicate]
    have h := List.length_take_le n bytes
    omega⟩

theorem readPrefix_eq (n : Nat) (bytes : List UInt8) :
    readPrefix n bytes = Vector.ofFn (fun j : Fin n => bytes.getD j.val 0) := by
  apply Vector.ext
  intro i hi
  simp only [readPrefix, Vector.getElem_mk, List.getElem_toArray, List.rightpad,
    Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases h : i < bytes.length
  · have ht : i < (bytes.take n).length := by rw [List.length_take]; omega
    rw [List.getElem_append_left ht, List.getElem_take, List.getElem?_eq_getElem h]
    rfl
  · have ht : (bytes.take n).length ≤ i := by
      rw [List.length_take]
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_of_not_gt h)
    rw [List.getElem_append_right ht, List.getElem_replicate, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

/-- SHAKE256 over a permutation `π`, read to `outputBytes` bytes: absorb the padded message, squeeze
`⌊(outputBytes - 1) / 136⌋ + 1` blocks and keep their first `outputBytes` bytes. -/
def shake256With (data : List UInt8) (outputBytes : Nat) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  pure (readPrefix outputBytes (blocks.flatMap Vector.toList))


def shake256WithOld (data : List UInt8) (outputBytes : Nat) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  pure (Vector.ofFn fun j : Fin outputBytes ↦ (blocks.flatMap Vector.toList).getD j.val 0)

theorem shake256With_migration : @shake256With = @shake256WithOld := by
  funext m _ π data n
  simp only [shake256With, shake256WithOld, readPrefix_eq]

end With

/-- SHAKE256 read to `outputBytes` bytes, over Keccak-f[1600]. -/
def shake256 (data : List UInt8) (outputBytes : Nat) : Vector UInt8 outputBytes :=
  Id.run (shake256With (fun s ↦ pure (keccakF1600 s)) data outputBytes)


end Keccak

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

/-- A pruning profile: the signer keeps the first `2^b` leaves of the top tree, an idea from Conduition
([hypertree pruning](https://github.com/conduition/hypertree-pruning-paper)). -/
inductive Profile where
  | standard
  | automated
deriving DecidableEq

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

/-! ### Key generation, signing, verification -/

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

def th (P address x : Bytes) : F Bytes :=
  (·.take N) <$> H.keccak256 (P ++ address ++ x)

def secrets (P S : Bytes) (count : Nat) (address : Bytes) : F (List Bytes) :=
  (chunks · N) <$> H.shake256 (P ++ address ++ S) (count * N)

def merkle (node : Nat → Nat → Bytes → F Bytes) : (height : Nat) → List Bytes → F (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun i ↦
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      pure (levels ++ [high])

def climb (node : Nat → Nat → Bytes → F Bytes) (value : Bytes) (index : Nat) (path : List Bytes) :
    F Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

def chain (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) : F Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ th H P (adrs layer tree CHAIN leaf i j) value) value

def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : F (List Nat) := do
  let h ← toNat <$> H.keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)
  pure ((List.range V).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

def wotsSecrets (P S : Bytes) (layer tree leaf : Nat) : F (List Bytes) :=
  secrets H P S V (adrs layer tree WOTS_PRF leaf)

def wotsPk (P S : Bytes) (layer tree leaf : Nat) : F Bytes := do
  let starts ← wotsSecrets H P S layer tree leaf
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain H P layer tree leaf i x 0 (W - 1)
  th H P (adrs layer tree WOTS_PK leaf) ends.flatten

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

def wotsPkFromSig (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : F (Option Bytes) := do
  let x ← digits H P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then pure none else do
    let ends ← (chunks (sig.drop 4) N).zipIdx.mapM fun (value, i) ↦
      chain H P layer tree leaf i value (x.getD i 0) (W - 1)
    some <$> th H P (adrs layer tree WOTS_PK leaf) ends.flatten

def treeNode (P : Bytes) (layer tree : Nat) : Nat → Nat → Bytes → F Bytes :=
  fun z i x ↦ th H P (adrs layer tree TREE 0 z i) x

def forsNode (P : Bytes) (tree leaf c : Nat) : Nat → Nat → Bytes → F Bytes :=
  fun z i x ↦ th H P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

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

def forsPkFromSig (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) : F Bytes := do
  let roots ← (indices.zip (chunks sig ((A + 1) * N))).zipIdx.mapM fun ((s, opening), c) ↦ do
    let node := forsNode H P tree leaf c
    let leafHash ← node 0 s (opening.take N)
    climb node leafHash s (chunks (opening.drop N) N)
  th H P (adrs 0 tree FORS_ROOTS leaf) roots.flatten

def digest (R P root m : Bytes) : F (Nat × List Nat) := do
  let d ← H.keccak256 (R ++ P ++ root ++ FRAME ++ m)
  let bits := toNat (d.take 20)
  let index := toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
  pure (index, (List.range K).map fun c ↦ bits / 2 ^ (160 - A * (c + 1)) % 2 ^ A)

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

def randomizer (sk : SecretKey) (m : Bytes) : (attempts R : Nat) → F (Option (Bytes × Nat × List Nat))
  | 0, _ => pure none
  | attempts + 1, R => do
      let (index, indices) ← digest H (be N R) sk.P sk.root m
      if (position index 2).2 < 2 ^ sk.b then pure (some (be N R, index, indices))
      else randomizer sk m attempts ((R + 1) % 2 ^ (8 * N))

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

def verifyLayer (P : Bytes) (index layer : Nat) (M sig : Bytes) : F (Option Bytes) := do
  let (tree, leaf) := position index layer
  let some pk ← wotsPkFromSig H P layer tree leaf M (sig.take (4 + V * N)) | pure none
  some <$> climb (treeNode H P layer tree) pk leaf (chunks (sig.drop (4 + V * N)) N)

def verify (pk m sig : Bytes) : F Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) ← digest H (sig.take N) P root m
    let (tree, leaf) := position index 0
    let M ← forsPkFromSig H P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    let some M ← verifyLayer H P index 0 M (s0.take (4 + V * N + 5 * N)) | pure false
    let s1 := s0.drop (4 + V * N + 5 * N)
    let some M ← verifyLayer H P index 1 M (s1.take (4 + V * N + 5 * N)) | pure false
    let s2 := s1.drop (4 + V * N + 5 * N)
    let some M ← verifyLayer H P index 2 M s2 | pure false
    pure (M == root)

end Gen


def concreteHashes : Hashes Id :=
  ⟨fun x => Keccak.digestBytes (Keccak.keccak256 x), fun x n => (Keccak.shake256 x n).toList⟩

end leanSphincs.Reference
