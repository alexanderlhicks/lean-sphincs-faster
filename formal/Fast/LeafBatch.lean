module

public import Fast.Wots
public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

/-- The first 32 starts use 72 rate lanes. The last four occupy lanes
4–12 of the fifth SHAKE block. Lanes 13–16 are unused. -/
def lastStarts (states : Blocks 4) : Four Node :=
  let e := states.2.2.2.2
  ShakeChains.unpackFour e.a04 e.a05 e.a06 e.a07 e.a08 e.a09 e.a10 e.a11 e.a12

/-- Pair the final four chains of two leaves. Both groups use chain
indices 32–35, each with its own leaf address. -/
def lastChains (t u : Nat → Packed) (a b : Four Node) : Eight Node :=
  if Chain8.eightChains then
    Chain8.run ⟨Chain8.templates t 32, Chain8.templates u 32⟩ ⟨a, b⟩ 0 (W - 1)
  else ⟨Chain8.batch4 t (W - 1) 32 a, Chain8.batch4 u (W - 1) 32 b⟩

@[inline] def compressionBlocks (pk x0 x1 x2 x3 : Packed) (last : Four Node) : Blocks 5 :=
  -- Five header lanes and 81 endpoint lanes fill five blocks and one
  -- lane of the sixth. Keccak padding begins immediately after that lane.
  let fifth := withNine last fun w0 w1 w2 w3 w4 w5 w6 w7 _ ↦
    ⟨x3.a09, x3.a10, x3.a11, x3.a12, x3.a13, x3.a14, x3.a15, x3.a16, x3.a17,
      w0, w1, w2, w3, w4, w5, w6, w7, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let sixth := withNine last fun _ _ _ _ _ _ _ _ w8 ↦
    ⟨w8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000,
      0, 0, 0, 0, 0, 0, 0, 0⟩
  prependPacked (n := 1) pk x0 x1 x2 x3 (fifth, sixth)

def leafBlocksWith (pk : Packed) (t : Nat → Packed)
    (states : Blocks 4) (last : Four Node) : Blocks 5 :=
  let (a, b, c, d, e) := states
  let (x0, x1, x2, x3) := first32 t (W - 1) a b c d e
  compressionBlocks pk x0 x1 x2 x3 last

def leafBlocks (P : Bytes) (layer tree leaf : Nat) (t : Nat → Packed)
    (states : Blocks 4) (last : Four Node) : Blocks 5 :=
  leafBlocksWith (readHeader (P ++ adrs layer tree WOTS_PK leaf)) t states last

def pairBlocksWith (chain pk : Nat → Packed) (i j : Nat) (a b : Blocks 4) : Blocks 5 × Blocks 5 :=
  let t := withHeight (chain i)
  let u := withHeight (chain j)
  let last := lastChains t u (lastStarts a) (lastStarts b)
  (leafBlocksWith (pk i) t a last.lo, leafBlocksWith (pk j) u b last.hi)

def pairBlocks (P : Bytes) (layer tree : Nat) : Nat → Nat → Blocks 4 → Blocks 4 → Blocks 5 × Blocks 5 :=
  pairBlocksWith (chainHeader P layer tree) (fun i ↦ readHeader (P ++ adrs layer tree WOTS_PK i))

def fourBlocksWith (chain pk : Nat → Packed) (xs : Four Nat) (ss : Four (Blocks 4)) :
    Four (Blocks 5) :=
  let (a, b) := pairBlocksWith chain pk xs.a xs.b ss.a ss.b
  let (c, d) := pairBlocksWith chain pk xs.c xs.d ss.c ss.d
  ⟨a, b, c, d⟩

def fourBlocks (P : Bytes) (layer tree : Nat) : Four Nat → Four (Blocks 4) → Four (Blocks 5) :=
  fourBlocksWith (chainHeader P layer tree) (fun i ↦ readHeader (P ++ adrs layer tree WOTS_PK i))

/-- Run SHAKE and compression across eight leaves. Unusual public parameter
lengths and multi-block SHAKE inputs retain the individual implementation. -/
def run8 (P S : Bytes) (layer tree : Nat) (leaves : Eight Nat) : Eight Node :=
  let inputs := leaves.map fun leaf ↦ P ++ adrs layer tree WOTS_PRF leaf ++ S
  if P.length = N ∧ shortInputs inputs.lo ∧ shortInputs inputs.hi then
    let states := squeeze8 4 (Eight.permute8 (inputs.map shakeBlock))
    compress8 ⟨fourBlocks P layer tree leaves.lo states.lo, fourBlocks P layer tree leaves.hi states.hi⟩
  else leaves.map (wotsPkNode P S layer tree)

/-- Preserve the actual leaf indices, including the offset of a parallel chunk. -/
def generate (P S : Bytes) (layer tree : Nat) : List Nat → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := run8 P S layer tree ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (generate P S layer tree rest))
  | rest => rest.map (wotsPkNode P S layer tree)

end leanSphincs.Fast.LeafBatch
