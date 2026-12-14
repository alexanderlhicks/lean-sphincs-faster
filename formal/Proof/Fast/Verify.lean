module

public import Fast.Verify
public import Proof.Fast.ViewVerify

@[expose] public section

namespace leanSphincs.Fast

open Spec

theorem verify_with_fast_hashes (pk msg sig : Bytes) :
    verify pk msg sig = Id.run (Gen.verify hashes pk msg sig) := by
  unfold verify
  split
  · rename_i h
    simp [Gen.verify, h]
  · rw [ViewVerify.verify_eq, Span.ofBytes_toBytes]

end leanSphincs.Fast
