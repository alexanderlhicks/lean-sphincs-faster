module

public import Fast.Verify
public import Proof.Fast.Wots
public import Proof.Fast.Tree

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
  have h : treeClimb = fun P layer tree leaf value path ↦
      Gen.climb (Gen.treeNode hashes P layer tree) value leaf path := by
    funext P layer tree leaf value path
    exact treeClimb_eq P layer tree leaf value path
  funext P index layer message signature
  simp only [verifyLayer, Gen.verifyLayer, wotsPkFromSig_eq, h]

theorem verify_with_fast_hashes (pk msg sig : Bytes) :
    verify pk msg sig = Id.run (Gen.verify hashes pk msg sig) := by
  have h : forsOpeningRoot = Gen.forsOpeningRoot hashes := by
    funext P tree keypair treeNumber leaf opening
    exact forsOpeningRoot_eq P tree keypair treeNumber leaf opening
  have recoverFors_eq : Gen.forsPkFromSigWith hashes forsOpeningRoot = Gen.forsPkFromSig hashes := by
    rw [h]
    rfl
  simp only [verify, Gen.verify, verifyLayer_eq, recoverFors_eq]

end leanSphincs.Fast
