module

public import Fast.Digest
import Proof.Spec.BridgeSign

@[expose] public section

namespace leanSphincs.Fast

open Spec

private theorem group_eq (d : Bytes) (hd : 20 ≤ d.length) (i : Nat) (hi : i + 5 ≤ 20) :
    toNat ((d.drop i).take 5) = toNat (d.take 20) / 256 ^ (20 - (i + 5)) % (256 ^ 5) := by
  have len : ((d.drop i).take 5).length = 5 := by
    rw [List.length_take, List.length_drop]; omega
  have bound := sign_toNat_lt ((d.drop i).take 5)
  rw [len] at bound
  have split := sign_toNat_take (d.take 20) (i + 5)
  rw [List.take_take, Nat.min_eq_left hi, List.length_take, Nat.min_eq_left hd,
    List.take_add, sign_toNat_append, len] at split
  rw [← split, Nat.mul_comm _ (256 ^ 5), Nat.mul_add_mod, Nat.mod_eq_of_lt bound]

set_option maxHeartbeats 600000 in
private theorem forsIndices_eq (d : Bytes) (hd : 20 ≤ d.length) :
    forsIndices d = (List.range K).map fun c ↦ toNat (d.take 20) / 2 ^ (160 - A * (c + 1)) % 2 ^ A := by
  unfold forsIndices forsGroup
  rw [group_eq d hd 0 (by decide), group_eq d hd 5 (by decide),
    group_eq d hd 10 (by decide), group_eq d hd 15 (by decide)]
  rw [show List.range K = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by rfl]
  simp only [A, List.map_cons, List.map_nil, List.cons.injEq, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, Nat.reducePow]
  generalize toNat (d.take 20) = n
  repeat' first | constructor | omega

theorem digest_eq (R P root m : Bytes) :
    digest R P root m = Gen.digest hashes R P root m := by
  have len (d : Keccak.Digest256) : 20 ≤ (digestBytes d).length := by
    simp [digestBytes, List.length_flatMap, wordBytes]
  simp only [digest, Gen.digest, hashes, List.append_assoc, Id.run, Bind.bind, Pure.pure,
    forsIndices_eq _ (len _)]

end leanSphincs.Fast
