module

public import Fast.Tree
public import Proof.Fast.Nodes
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

private theorem appendByte (head tail : Bytes) (i : Nat) :
    byte (head ++ tail).toArray i =
      if i < head.length then byte head.toArray i else byte tail.toArray (i - head.length) := by
  simp only [byte_list, List.getElem?_append]
  split <;> rfl

private theorem treePrefix_length (P : Bytes) (layer tree kind keypair : Nat) (hP : P.length = N) :
    (treePrefix P layer tree kind keypair).length = 32 := by
  simp [treePrefix, hP, be_length, N]

private theorem treePrefix_words (P value : Bytes) (layer tree kind keypair z i : Nat) :
    (treePrefix P layer tree kind keypair ++ be 4 z) ++ be 4 i ++ value =
      P ++ adrs layer tree kind keypair z i ++ value := by
  simp [treePrefix, adrs, List.append_assoc]

private theorem withHeight_eq (head : Bytes) (height : Nat) (hh : head.length = 32) :
    withHeight (singleInit head.toArray) height = singleInit (head ++ be 4 height).toArray := by
  have hout (i : Nat) (hi : 32 ≤ i) : head[i]? = none :=
    List.getElem?_eq_none (by simpa only [hh] using hi)
  simp only [withHeight, singleInit, loadBlock, readWord, appendByte head, hh]
  simp (disch := decide) [heightLane, be4_bytes, byte_list, hout]
  rfl

set_option maxHeartbeats 1500000 in
private theorem parentBlock_eq (head left right : Bytes) (index : Nat)
    (hh : head.length = 36) (hl : left.length = 18) (hr : right.length = 18) :
    parentBlock (singleInit head.toArray) index (readNode left) (readNode right) =
      singleInit (padSingle (head ++ be 4 index ++ (left ++ right))) := by
  have hd : (head ++ be 4 index ++ (left ++ right)).length = 76 := by
    simp [hh, hl, hr, be_length]
  have hp := padSingle_byte (head ++ be 4 index ++ (left ++ right)) (by omega)
  simp only [parentBlock, readNode, singleInit, loadBlock, readWord, hp, hd,
    chainDataByte _ _ _ hh, appendByte left right, hl]
  simp [hh, hl, hr, byte_list, counterLane, UInt64.or_assoc, be4_bytes,
    -UInt64.toUInt64_toUInt16, -UInt64.toUInt16_or]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
      -UInt64.toUInt64_toUInt16, -UInt64.toUInt16_or]

private theorem shortDigest_eq (data : Bytes) (h : data.length < Keccak.rate) :
    (Keccak.digestBytes (singleDigest data)).take N = (hashes.keccak256 data).run.take N := by
  simp only [hashes, digestBytes_eq, keccak256Short_eq, ← singleDigest_eq data h]
  rfl

/-- The packed parent hash applies the shared Keccak path to the byte encoding of a pair of nodes. -/
theorem parentHash_eq (P left right : Bytes) (layer tree kind keypair z i : Nat)
    (hP : P.length = N) (hl : left.length = N) (hr : right.length = N) :
    writeNode (parentHash (singleInit (treePrefix P layer tree kind keypair).toArray)
      z i (readNode left) (readNode right)) =
      Gen.th hashes P (adrs layer tree kind keypair z i) (left ++ right) := by
  have hp := treePrefix_length P layer tree kind keypair hP
  have hz : (treePrefix P layer tree kind keypair ++ be 4 z).length = 36 := by simp [hp, be_length]
  unfold parentHash
  rw [withHeight_eq _ _ hp, parentBlock_eq _ _ _ _ hz hl hr, writeNode_digest]
  change (Keccak.digestBytes (singleDigest (_ ++ be 4 i ++ (left ++ right)))).take N = _
  rw [treePrefix_words]
  exact shortDigest_eq _ (by simp [hP, hl, hr, adrs, be_length, N, Keccak.rate])

theorem leafHash_eq (P value : Bytes) (layer tree kind keypair z i : Nat)
    (hP : P.length = N) (hv : value.length = N) :
    writeNode (chainStep (withHeight (singleInit (treePrefix P layer tree kind keypair).toArray) z)
      (readNode value) i) = Gen.th hashes P (adrs layer tree kind keypair z i) value := by
  have hp := treePrefix_length P layer tree kind keypair hP
  have hz : (treePrefix P layer tree kind keypair ++ be 4 z).length = 36 := by simp [hp, be_length]
  unfold chainStep
  rw [withHeight_eq _ _ hp, chainBlock_eq _ _ _ hz hv, writeNode_digest]
  change (Keccak.digestBytes (singleDigest (_ ++ be 4 i ++ value))).take N = _
  rw [treePrefix_words]
  exact shortDigest_eq _ (by simp [hP, hv, adrs, be_length, N, Keccak.rate])

end leanSphincs.Fast
