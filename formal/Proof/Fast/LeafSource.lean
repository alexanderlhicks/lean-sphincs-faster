module

public import Fast.LeafSource
public import Proof.Fast.LeafBatch

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak

theorem treeSource_eq (P S : Bytes) (layer tree : Nat) (first : Nat) :
    treeSource P S layer tree first =
      Tree8.Source.leaves (fun i ↦ run8 P S layer tree (Tree8.indices i)) first := rfl

theorem generateTree_eq (P S : Bytes) (layer tree : Nat) (xs : List Nat) :
    generateTree P S layer tree xs = generate P S layer tree xs := rfl

end leanSphincs.Fast.LeafBatch
