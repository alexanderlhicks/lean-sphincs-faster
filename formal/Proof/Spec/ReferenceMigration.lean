module

public import Scheme.Core.Reference
public import Proof.Spec.BridgeKeygen
import all Batteries.Data.List.Basic

@[expose] public section

namespace ReferenceMigration

open leanSphincs.Spec (position N V A K)
set_option maxHeartbeats 1000000

abbrev Core := leanSphincs.Reference.Bytes

def adapt (H : leanSphincs.Spec.Hashes Id) : leanSphincs.Reference.Hashes Id :=
  ⟨H.keccak256, H.shake256⟩

private theorem chunks_eq (xs : Core) (n : Nat) :
    leanSphincs.Reference.chunks xs n = leanSphincs.Spec.chunks xs n := by
  match xs, n with
  | [], n => simp [leanSphincs.Reference.chunks, leanSphincs.Spec.chunks, List.toChunks]
  | x :: tail, 0 => simp [leanSphincs.Reference.chunks, leanSphincs.Spec.chunks, List.toChunks]
  | x :: tail, n + 1 =>
    have h := leanSphincs.Spec.toChunks_eq_cons (n + 1) (Nat.succ_pos n) (x :: tail) (by simp)
    rw [leanSphincs.Spec.chunks, h, leanSphincs.Reference.chunks]
    simp only [List.take_succ_cons, List.drop_succ_cons]
    rw [chunks_eq (tail.drop n) (n + 1), leanSphincs.Spec.chunks]
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)

private theorem wots_eq (H : leanSphincs.Spec.Hashes Id) (P : Core)
    (layer tree leaf : Nat) (M sig : Core) :
    leanSphincs.Reference.Gen.wotsPkFromSig (adapt H) P layer tree leaf M sig =
      leanSphincs.Spec.Gen.wotsPkFromSig H P layer tree leaf M sig := by
  simp only [leanSphincs.Reference.Gen.wotsPkFromSig, leanSphincs.Spec.Gen.wotsPkFromSig, chunks_eq]
  rfl

private theorem fors_eq (H : leanSphincs.Spec.Hashes Id) (P : Core)
    (tree leaf : Nat) (indices : List Nat) (sig : Core) :
    leanSphincs.Reference.Gen.forsPkFromSig (adapt H) P tree leaf indices sig =
      leanSphincs.Spec.Gen.forsPkFromSig H P tree leaf indices sig := by
  simp only [leanSphincs.Reference.Gen.forsPkFromSig, leanSphincs.Spec.Gen.forsPkFromSig, chunks_eq]
  rfl

private theorem position_eq : @leanSphincs.Reference.position = @leanSphincs.Spec.position := rfl

private theorem treeNode_eq (H : leanSphincs.Spec.Hashes Id) :
    leanSphincs.Reference.Gen.treeNode (adapt H) = leanSphincs.Spec.Gen.treeNode H := rfl

private theorem climb_eq :
    @leanSphincs.Reference.Gen.climb Id _ = @leanSphincs.Spec.Gen.climb Id _ := rfl

private theorem digest_eq (H : leanSphincs.Spec.Hashes Id) :
    leanSphincs.Reference.Gen.digest (adapt H) = leanSphincs.Spec.Gen.digest H := rfl

private theorem N_eq : leanSphincs.Reference.N = leanSphincs.Spec.N := rfl
private theorem V_eq : leanSphincs.Reference.V = leanSphincs.Spec.V := rfl
private theorem A_eq : leanSphincs.Reference.A = leanSphincs.Spec.A := rfl
private theorem K_eq : leanSphincs.Reference.K = leanSphincs.Spec.K := rfl
private theorem SIG_eq : leanSphincs.Reference.SIG = leanSphincs.Spec.SIG := rfl
private theorem MSG_LEN_eq : leanSphincs.Reference.MSG_LEN = leanSphincs.Spec.MSG_LEN := rfl

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) :
    (x >>= f) = f x := rfl

set_option linter.auxLemma false in
private theorem matcher_eq :
    @leanSphincs.Reference.Gen.signLayer.match_1 = @leanSphincs.Spec.Gen.signLayer.match_1 := by
  funext motive x someCase noneCase
  cases x <;> rfl

private theorem layer_eq (H : leanSphincs.Spec.Hashes Id) (P : Core)
    (index layer : Nat) (M sig : Core) :
    leanSphincs.Reference.Gen.verifyLayer (adapt H) P index layer M sig =
      leanSphincs.Spec.Gen.verifyLayer H P index layer M sig := by
  simp only [leanSphincs.Reference.Gen.verifyLayer, leanSphincs.Spec.Gen.verifyLayer, position_eq,
    treeNode_eq, climb_eq, N_eq, V_eq, wots_eq, chunks_eq, id_bind]
  simp only [matcher_eq]

theorem verify_migration (H : leanSphincs.Spec.Hashes Id) (pk m sig : Core) :
    leanSphincs.Reference.Gen.verify (adapt H) pk m sig =
      leanSphincs.Spec.Gen.verify H pk m sig := by
  simp only [leanSphincs.Reference.Gen.verify, leanSphincs.Spec.Gen.verify, position_eq, digest_eq,
    N_eq, V_eq, A_eq, K_eq, SIG_eq, MSG_LEN_eq, fors_eq, layer_eq, id_bind]
  simp only [matcher_eq]

end ReferenceMigration
