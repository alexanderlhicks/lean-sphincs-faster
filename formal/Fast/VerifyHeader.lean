module

public import Fast.Tree

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The public seed and address prefix in the first lanes of a single block. -/
def verifyHeader (P : Bytes) (layer tree kind keypair : Nat) : Packed :=
  singleInit (treePrefix P layer tree kind keypair).toArray

end leanSphincs.Fast
