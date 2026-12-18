module

public import Fast.LeafBatch
public import HashSigTools.Fast.Tree8

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak

def treeSource (P S : Bytes) (layer tree : Nat) (first : Nat) : Tree8.Source :=
  .leaves (fun i ↦ run8 P S layer tree (Tree8.indices i)) first

def generateTree (P S : Bytes) (layer tree : Nat) (xs : List Nat) : List Node :=
  generate P S layer tree xs

end leanSphincs.Fast.LeafBatch
