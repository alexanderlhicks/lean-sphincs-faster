module

public import Fast.LeafBatch
public import HashSigTools.Fast.LeafInput
public import HashSigTools.Fast.Tree8

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

/-- Pack the padded PRF input once per tree. Only the key-pair index
changes across leaves. Keep the general reader for multi-block inputs. -/
def treeSource (P S : Bytes) (layer tree : Nat) (first : Nat) : Tree8.Source :=
  if P.length = N ∧ 40 + S.length < Keccak.rate then
    let zero := shakeBlock (P ++ adrs layer tree WOTS_PRF 0 ++ S)
    .leaves (fun i ↦
      let leaves := Tree8.indices i
      let states := squeeze8 4 (Eight.permute8 (leaves.map (withLeaf zero)))
      compress8 ⟨fourBlocks P layer tree leaves.lo states.lo, fourBlocks P layer tree leaves.hi states.hi⟩) first
  else .leaves (fun i ↦ run8 P S layer tree (Tree8.indices i)) first

end leanSphincs.Fast.LeafBatch
