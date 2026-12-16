module

public import Fast.LeafBatch
public import HashSigTools.Fast.LeafInput
public import HashSigTools.Fast.Tree8

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

def packedBatch (t : Templates) (leaves : Eight Nat) : Eight Node :=
  let states := squeeze8 4 (Eight.permute8 (leaves.map (withLeaf t.prf)))
  let chain := withLeaf t.chain
  let pk := withLeaf t.pk
  compress8 ⟨fourBlocksWith chain pk leaves.lo states.lo, fourBlocksWith chain pk leaves.hi states.hi⟩

/-- Share three domain-separated templates across the tree or key-generation
chunk. Multi-block PRF inputs retain the general sponge path. -/
@[inline] def withBatch {α : Type} (P S : Bytes) (layer tree : Nat)
    (use : (Eight Nat → Eight Node) → α) : α :=
  if P.length = N ∧ 40 + S.length < Keccak.rate then
    let prf := shakeBlock (P ++ adrs layer tree WOTS_PRF 0 ++ S)
    let chain := chainHeader P layer tree 0
    let pk := readHeader (P ++ adrs layer tree WOTS_PK 0)
    use (packedBatch ⟨prf, chain, pk⟩)
  else use (run8 P S layer tree)

def treeSource (P S : Bytes) (layer tree : Nat) (first : Nat) : Tree8.Source :=
  withBatch P S layer tree fun batch ↦ .leaves (fun i ↦ batch (Tree8.indices i)) first

def generateTree (P S : Bytes) (layer tree : Nat) (xs : List Nat) : List Node :=
  withBatch P S layer tree fun batch ↦
    mapBatches batch (generate P S layer tree) xs

end leanSphincs.Fast.LeafBatch
