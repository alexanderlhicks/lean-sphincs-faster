module

public import Fast.LeafSource
public import Proof.Fast.LeafBatch
public import HashSigTools.Proof.LeafInput

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

private theorem prf_eq (P S : Bytes) (layer tree : Nat) (i : Nat) (hp : P.length = N) :
    withLeaf (shakeBlock (P ++ adrs layer tree WOTS_PRF 0 ++ S)) i =
      shakeBlock (P ++ adrs layer tree WOTS_PRF i ++ S) := by
  let head := P ++ be 1 layer ++ be 8 tree ++ be 1 WOTS_PRF
  have hh : head.length = 28 := by simp [head, be_length, hp, N]
  have h := withLeaf_shakeBlock head (be 4 0 ++ be 4 0 ++ S) hh i
  simp only [head, adrs, List.append_assoc, be4_bytes, indexBytes] at h ⊢
  exact h

private theorem chain_eq (P : Bytes) (layer tree : Nat) (hp : P.length = N) :
    withLeaf (chainHeader P layer tree 0) = chainHeader P layer tree := by
  funext i
  let head := P ++ be 1 layer ++ be 8 tree ++ be 1 CHAIN
  have hh : head.length = 28 := by simp [head, be_length, hp, N]
  simpa only [chainHeader, chainHead, treePrefix, head, be4_bytes, indexBytes] using
    withLeaf_singleInit head hh i

private theorem pk_eq (P : Bytes) (layer tree : Nat) (hp : P.length = N) :
    withLeaf (readHeader (P ++ adrs layer tree WOTS_PK 0)) =
      fun i ↦ readHeader (P ++ adrs layer tree WOTS_PK i) := by
  funext i
  let head := P ++ be 1 layer ++ be 8 tree ++ be 1 WOTS_PK
  have hh : head.length = 28 := by simp [head, be_length, hp, N]
  simpa only [head, adrs, List.append_assoc, be4_bytes, indexBytes] using
    withLeaf_readHeader head (be 4 0 ++ be 4 0) hh i

attribute [local irreducible] compress8 squeeze8 withLeaf shakeBlock readHeader chainHeader in
theorem withBatch_eq {α : Type} (P S : Bytes) (layer tree : Nat)
    (use : (Eight Nat → Eight Node) → α) :
    withBatch P S layer tree use = use (run8 P S layer tree) := by
  unfold withBatch
  split
  · rename_i h
    obtain ⟨hp, hs⟩ := h
    apply congrArg use
    funext leaves
    have short (j : Nat) : (P ++ adrs layer tree WOTS_PRF j ++ S).length < Keccak.rate := by
      simpa only [adrs, List.length_append, be_length, hp, N] using hs
    unfold run8 packedBatch
    simp only [Eight.map, Four.map, shortInputs, short, hp, and_self, ↓reduceIte,
      prf_eq P S layer tree _ hp, chain_eq P layer tree hp, pk_eq P layer tree hp, fourBlocks]
  · rfl

theorem treeSource_eq (P S : Bytes) (layer tree : Nat) (first : Nat) :
    treeSource P S layer tree first =
      Tree8.Source.leaves (fun i ↦ run8 P S layer tree (Tree8.indices i)) first := by
  rw [treeSource, withBatch_eq]

theorem generateTree_eq (P S : Bytes) (layer tree : Nat) (xs : List Nat) :
    generateTree P S layer tree xs = generate P S layer tree xs := by
  rw [generateTree, withBatch_eq, mapBatches_eq _ _ _ (run8_eq P S layer tree)
    (generate_eq P S layer tree), generate_eq]

end leanSphincs.Fast.LeafBatch
