module

public import Fast.Verify
public import Proof.Fast.ViewVerify

@[expose] public section

namespace leanSphincs.Fast

open Spec

theorem verifyBuffer_eq (pk msg : Bytes) (sig : ByteArray) :
    verifyBuffer pk msg sig = Id.run (Gen.verify hashes pk msg sig.data.toList) := by
  rw [verifyBuffer, ViewVerify.verify_eq, Span.toBytes_eq]
  simp [List.take_of_length_le (show sig.data.toList.length ≤ sig.size by simp)]

private theorem push_tail (buf : ByteArray) (xs : Bytes) :
    (xs.foldl ByteArray.push buf).data.toList = buf.data.toList ++ xs := by
  induction xs generalizing buf with
  | nil => simp
  | cons a xs ih => simp [ih]

/-- An early return can only replace an oversized input by an oversized buffer. -/
private theorem fillSignature_spec (xs : Bytes) (buf : ByteArray) :
    (fillSignature xs buf).data.toList = buf.data.toList ++ xs ∨
      SIG < (fillSignature xs buf).size ∧ SIG < buf.size + xs.length := by
  induction xs, buf using fillSignature.induct with
  | case1 xs buf h =>
    rw [fillSignature.eq_def, ite_eq_left h]
    exact .inr ⟨h, by omega⟩
  | case2 buf h a b c d e f g k rest half ih =>
    dsimp only [half] at ih
    rw [fillSignature.eq_def, ite_eq_right h]
    rcases ih with ok | ⟨large, total⟩
    · left
      simpa using ok
    · right
      refine ⟨large, ?_⟩
      simp only [ByteArray.size_push] at total
      simp only [List.length_cons]
      omega
  | case3 buf h tail short =>
    rw [fillSignature.eq_def, ite_eq_right h]
    split
    · exact (short _ _ _ _ _ _ _ _ _ rfl).elim
    · exact .inl (push_tail _ _)

theorem verify_with_fast_hashes (pk msg sig : Bytes) :
    verify pk msg sig = Id.run (Gen.verify hashes pk msg sig) := by
  rw [verify, verifyBuffer_eq]
  have h : (signatureBuffer sig).data.toList = sig ∨
      SIG < (signatureBuffer sig).size ∧ SIG < sig.length := by
    simpa only [signatureBuffer, show (ByteArray.emptyWithCapacity (SIG + 8)).size = 0 from rfl,
      show (ByteArray.emptyWithCapacity (SIG + 8)).data.toList = [] from rfl, List.nil_append,
      Nat.zero_add] using fillSignature_spec sig (ByteArray.emptyWithCapacity (SIG + 8))
  rcases h with ok | ⟨large, total⟩
  · rw [ok]
  · simp [Gen.verify, Nat.ne_of_gt large, Nat.ne_of_gt total]

end leanSphincs.Fast
