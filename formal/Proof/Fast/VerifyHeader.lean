module

public import Fast.VerifyHeader
public import Proof.Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

private theorem be8_bytes (x : Nat) :
    be 8 x = [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8,
      (x >>> 32).toUInt8, (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8,
      x.toUInt8] := by
  simp only [Nat.shiftRight_eq_div_pow]
  change [(x / 2^56).toUInt8, (x / 2^48).toUInt8, (x / 2^40).toUInt8, (x / 2^32).toUInt8,
    (x / 2^24).toUInt8, (x / 2^16).toUInt8, (x / 2^8).toUInt8, (x / 1).toUInt8] = _
  rw [Nat.div_one]

private theorem be1_byte (x : Nat) : be 1 x = [x.toUInt8] := by
  change [(x / 1).toUInt8] = _
  rw [Nat.div_one]

theorem compressionAddress_eq (layer tree kind keypair : Nat) :
    compressionAddress layer tree kind keypair = adrs layer tree kind keypair := by
  rw [adrs, be1_byte, be8_bytes, be1_byte, be4_bytes]
  rfl

set_option maxRecDepth 4096 in
theorem verifyHeader_eq (P : Bytes) (layer tree kind keypair : Nat) :
    verifyHeader P layer tree kind keypair = singleInit (treePrefix P layer tree kind keypair).toArray := by
  unfold verifyHeader
  split
  · rw [treePrefix, be1_byte, be8_bytes, be1_byte, be4_bytes]
    rw [← show ∀ xs, (popRate xs).1 = singleInit xs.toArray from
      fun xs ↦ congrArg Prod.fst (popRate_eq xs)]
    simp only [List.cons_append, List.nil_append, popRate, popWord, headerWord]
    simp [readWord, byte_list]
  · rfl

end leanSphincs.Fast
