module

public import Fast.VerifyHeader
public import Proof.Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem verifyHeader_eq (P : Bytes) (layer tree kind keypair : Nat) :
    verifyHeader P layer tree kind keypair = singleInit (treePrefix P layer tree kind keypair).toArray :=
  rfl

end leanSphincs.Fast
