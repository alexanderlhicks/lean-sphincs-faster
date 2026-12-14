module

public import Fast.Verify
public import Proof.Fast.Wots

@[expose] public section

namespace leanSphincs.Fast

open Spec

private theorem wotsPkFromSig_eq : wotsPkFromSig = Gen.wotsPkFromSig hashes := by
  have h : chain = Gen.chain hashes := by
    funext P layer tree leaf chainIndex value start stop
    exact chain_eq P value layer tree leaf chainIndex start stop
  simp only [wotsPkFromSig, h]
  rfl

private theorem verifyLayer_eq : verifyLayer = Gen.verifyLayer hashes := by
  simp only [verifyLayer, wotsPkFromSig_eq]
  rfl

theorem verify_with_fast_hashes (pk msg sig : Bytes) :
    verify pk msg sig = Id.run (Gen.verify hashes pk msg sig) := by
  simp only [verify, verifyLayer_eq]
  rfl

end leanSphincs.Fast
