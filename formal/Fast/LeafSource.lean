module

public import Fast.LeafBatch

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak

def generateTree (P S : Bytes) (layer tree : Nat) (xs : List Nat) : List Node :=
  generate P S layer tree xs

end leanSphincs.Fast.LeafBatch
