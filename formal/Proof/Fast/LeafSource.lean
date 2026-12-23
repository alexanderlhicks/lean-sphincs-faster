module

public import Fast.LeafSource
public import Proof.Fast.LeafBatch

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak

theorem generateTree_eq (P S : Bytes) (layer tree : Nat) (xs : List Nat) :
    generateTree P S layer tree xs = generate P S layer tree xs := rfl

end leanSphincs.Fast.LeafBatch
