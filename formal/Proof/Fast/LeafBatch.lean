module

public import Fast.LeafBatch
public import Proof.Fast.Wots
public import HashSigTools.Proof.Leaf8

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

private def individual (P : Bytes) (layer tree i : Nat) (a : Blocks 4) : Blocks 5 :=
  let t := withHeight (chainHeader P layer tree i)
  leafBlocks P layer tree i t a (Chain8.batch4 t (W - 1) 32 (lastStarts a))

private theorem lastChains_eq (t u : Nat → Packed) (a b : Four Node) :
    lastChains t u a b =
      ⟨Chain8.batch4 t (W - 1) 32 a, Chain8.batch4 u (W - 1) 32 b⟩ := by
  unfold lastChains
  split
  · simp only [Chain8.batch4, Chain8.run_eq, Chain18.run_eq, Eight.zipWith]
  · rfl

private theorem fourBlocks_eq (P : Bytes) (layer tree : Nat) (xs : Four Nat) (ss : Four (Blocks 4)) :
    fourBlocks P layer tree xs ss = xs.zipWith (individual P layer tree) ss := by
  simp only [fourBlocks, fourBlocksWith, pairBlocksWith, lastChains_eq]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Check the fixed layout against the lane-list reader and compressor
for an arbitrary initial SHAKE state, including the last four chains. -/
private theorem leafBlocks_eq (P : Bytes) (layer tree leaf : Nat) (s : Packed) :
    digestBlocks (individual P layer tree leaf (squeezeBlocks 4 s)) =
      digestNode (Compression.absorbWords (pack (Vector.replicate 25 0))
        (Compression.prefixWords 5 (P ++ adrs layer tree WOTS_PK leaf)
          (Chain8.endpointWords (withHeight (chainHeader P layer tree leaf))
            (W - 1) (V / 4) (ShakeChains.squeezeLanes 4 s)))) := by
  rfl

set_option maxRecDepth 8192 in
private theorem short_leaf (P S : Bytes) (layer tree i : Nat) (hp : P.length = N)
    (h : (P ++ adrs layer tree WOTS_PRF i ++ S).length < Keccak.rate) :
    digestBlocks (individual P layer tree i
      (squeezeBlocks 4 (permute (shakeBlock (P ++ adrs layer tree WOTS_PRF i ++ S))))) =
      wotsPkNode P S layer tree i := by
  have hh : (P ++ adrs layer tree WOTS_PK i).length = 40 := by simp [hp, adrs, be_length, N]
  rw [leafBlocks_eq]
  unfold wotsPkNode
  rw [ite_eq_left hp]
  unfold compress Compression.digest
  rw [Chain8.endpoints_eq]
  unfold ShakeChains.endpoints
  dsimp only
  rw [ite_eq_left ⟨hh, groups_length _ _ _ _⟩, Chain8.endpointWords_eq, lanes_short _ _ h]
  unfold Chain8.batch4 Chain8.templates
  rw [show (V / 4 * 72 - 1) / Keccak.rate = 4 by decide]
  generalize Compression.absorbWords _ _ = state
  rfl

theorem run8_eq (P S : Bytes) (layer tree : Nat) (xs : Eight Nat) :
    run8 P S layer tree xs = xs.map (wotsPkNode P S layer tree) := by
  unfold run8
  dsimp only
  split
  · rename_i h
    obtain ⟨hp, lo, hi⟩ := h
    rw [compress8_eq, fourBlocks_eq, fourBlocks_eq, squeeze8_eq, Eight.permute8_eq]
    simp only [Eight.map, Four.map, Four.zipWith,
      short_leaf P S layer tree _ hp lo.1, short_leaf P S layer tree _ hp lo.2.1,
      short_leaf P S layer tree _ hp lo.2.2.1, short_leaf P S layer tree _ hp lo.2.2.2,
      short_leaf P S layer tree _ hp hi.1, short_leaf P S layer tree _ hp hi.2.1,
      short_leaf P S layer tree _ hp hi.2.2.1, short_leaf P S layer tree _ hp hi.2.2.2]
  · rfl

theorem generate_eq (P S : Bytes) (layer tree : Nat) (xs : List Nat) :
    generate P S layer tree xs = xs.map (wotsPkNode P S layer tree) := by
  induction xs using generate.induct P S layer tree with
  | case1 a b c d e f g h rest ih => rw [generate, run8_eq, ih]; rfl
  | case2 rest h => rw [generate.eq_2 _ _ _ _ _ h]

end leanSphincs.Fast.LeafBatch
