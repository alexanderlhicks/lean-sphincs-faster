module

public import Fast.Wots
public import Proof.Fast.SingleBlock
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem wordBytes_eq : wordBytes = Keccak.wordBytes := by
  funext word
  rfl

theorem digestBytes_eq : digestBytes = Keccak.digestBytes := by
  funext digest
  exact congrArg (fun encode ↦ digest.toList.flatMap encode) wordBytes_eq

private theorem byte_outside (data : Bytes) (i : Nat) (h : data.length ≤ i) :
    byte data.toArray i = 0 := by
  rw [byte_list, List.getElem?_eq_none h]
  rfl

private theorem be4_bytes (step : Nat) :
    be 4 step = [(step >>> 24).toUInt8, (step >>> 16).toUInt8,
      (step >>> 8).toUInt8, step.toUInt8] := by
  change [(step / 16777216).toUInt8, (step / 65536).toUInt8,
    (step / 256).toUInt8, (step / 1).toUInt8] = _
  simp [Nat.shiftRight_eq_div_pow]

private theorem be_length (width x : Nat) : (be width x).length = width := by
  simp [be]

private theorem chainDataByte (head value : Bytes) (step : Nat) (hlen : head.length = 36) (i : Nat) :
    byte (head ++ be 4 step ++ value).toArray i =
      if i < 36 then byte head.toArray i
      else if i < 40 then byte (be 4 step).toArray (i - 36)
      else byte value.toArray (i - 40) := by
  simp only [byte_list, List.getElem?_append, List.length_append, hlen, be_length]
  split <;> rename_i h
  · split <;> rename_i h' <;> simp only [h, h', Nat.reduceAdd] at *
  · have hi : ¬ i < 36 := by omega
    simp [hi]

private theorem chainBlock_eq (head value : Bytes) (step : Nat)
    (hh : head.length = 36) (hv : value.length = 18) :
    chainBlock (singleInit head.toArray) step (readNode value) =
      singleInit (padSingle (head ++ be 4 step ++ value)) := by
  have hd : (head ++ be 4 step ++ value).length = 58 := by simp [hh, hv, be_length]
  have hp := padSingle_byte (head ++ be 4 step ++ value) (by omega)
  simp only [chainBlock, readNode, singleInit, loadBlock, readWord, hp, hd, chainDataByte _ _ _ hh]
  simp [byte_outside, hh, hv, counterLane, UInt64.or_assoc, be4_bytes, byte_list]
  have fits (x : UInt8) : (x.toUInt64 <<< (8 : UInt64)) < (65536 : UInt64) := by
    change (x.toUInt64 <<< (8 : UInt64)).toNat < (65536 : UInt64).toNat
    have hx := x.toNat_lt
    simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
    change (x.toNat <<< 8) % 2 ^ 64 < 65536
    rw [Nat.shiftLeft_eq]
    omega
  rw [UInt64.mod_eq_of_lt (fits _)]

private theorem writeNode_digest (state : Packed) :
    writeNode (digestNode state) = (Keccak.digestBytes (packedDigest state)).take N := by
  have h (x : UInt64) : (x.toUInt16 >>> 8).toUInt8 = (x >>> 8).toUInt8 := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp [BitVec.ushiftRight_eq']
  unfold writeNode digestNode
  dsimp only
  rw [h, UInt64.toUInt8_toUInt16, wordBytes_eq]
  unfold Keccak.digestBytes packedDigest Keccak.wordBytes N
  rfl

private theorem writeNode_length (node : Node) : (writeNode node).length = N := by
  simp [writeNode, wordBytes_eq, Keccak.wordBytes, N]

private theorem wordRoundTrip (x : UInt64) :
    x.toUInt8.toUInt64 ||| ((x >>> 8).toUInt8.toUInt64 <<< 8) |||
        ((x >>> 16).toUInt8.toUInt64 <<< 16) ||| ((x >>> 24).toUInt8.toUInt64 <<< 24) |||
        ((x >>> 32).toUInt8.toUInt64 <<< 32) ||| ((x >>> 40).toUInt8.toUInt64 <<< 40) |||
        ((x >>> 48).toUInt8.toUInt64 <<< 48) ||| ((x >>> 56).toUInt8.toUInt64 <<< 56) = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

private theorem halfWordRoundTrip (x : UInt16) :
    (x.toUInt8.toUInt64 ||| ((x >>> 8).toUInt8.toUInt64 <<< 8)).toUInt16 = x := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt16.toUInt64_toUInt8, -UInt64.toUInt16_or]

private theorem readNode_writeNode (node : Node) : readNode (writeNode node) = node := by
  rcases node with ⟨lo, mid, hi⟩
  have width : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp [readNode, writeNode, wordBytes_eq, Keccak.wordBytes, width, readWord, byte_list,
    -UInt64.toUInt64_toUInt8, -UInt16.toUInt64_toUInt8, -UInt64.toUInt16_or,
    wordRoundTrip, halfWordRoundTrip]

private theorem chainPrefix_length (P : Bytes) (layer tree leaf chainIndex : Nat) (h : P.length = N) :
    (chainPrefix P layer tree leaf chainIndex).length = 36 := by
  simp [chainPrefix, h, be_length, N]

private theorem chainPrefix_append (P value : Bytes) (layer tree leaf chainIndex step : Nat) :
    chainPrefix P layer tree leaf chainIndex ++ be 4 step ++ value =
      P ++ adrs layer tree CHAIN leaf chainIndex step ++ value := by
  simp [chainPrefix, adrs, List.append_assoc]

private theorem chainStep_eq (P value : Bytes) (layer tree leaf chainIndex step : Nat)
    (hP : P.length = N) (hv : value.length = N) :
    writeNode (chainStep (singleInit (chainPrefix P layer tree leaf chainIndex).toArray)
      (readNode value) step) = Gen.th hashes P (adrs layer tree CHAIN leaf chainIndex step) value := by
  have hh := chainPrefix_length P layer tree leaf chainIndex hP
  unfold chainStep
  rw [chainBlock_eq _ _ _ hh hv, writeNode_digest]
  change (Keccak.digestBytes (singleDigest (_ ++ be 4 step ++ value))).take N = _
  rw [chainPrefix_append]
  have hs : (P ++ adrs layer tree CHAIN leaf chainIndex step ++ value).length < Keccak.rate := by
    simp [hP, hv, adrs, be_length, N, Keccak.rate]
  simp only [Gen.th, hashes, digestBytes_eq, keccak256Short_eq, ← singleDigest_eq _ hs]
  rfl

private theorem foldChain_eq (P : Bytes) (layer tree leaf chainIndex : Nat) (hP : P.length = N)
    (steps : List Nat) (node : Node) :
    writeNode (steps.foldl (chainStep (singleInit (chainPrefix P layer tree leaf chainIndex).toArray)) node) =
      steps.foldlM (fun value step ↦ Gen.th hashes P (adrs layer tree CHAIN leaf chainIndex step) value)
        (writeNode node) := by
  induction steps generalizing node with
  | nil => rfl
  | cons step steps ih =>
    rw [List.foldl_cons, List.foldlM_cons,
      ← chainStep_eq _ _ _ _ _ _ _ hP (writeNode_length node), readNode_writeNode]
    exact ih _

/-- The fast chain implements the reference for arbitrary parameters and byte strings. -/
theorem chain_eq (P value : Bytes) (layer tree leaf chainIndex start stop : Nat) :
    chain P layer tree leaf chainIndex value start stop =
      Gen.chain hashes P layer tree leaf chainIndex value start stop := by
  unfold chain
  split
  · rename_i h
    unfold Gen.chain
    generalize (List.range' start (stop - start)) = steps
    cases steps with
    | nil => rfl
    | cons step steps =>
      dsimp only
      rw [List.foldlM_cons, foldChain_eq _ _ _ _ _ h.1,
        chainStep_eq _ _ _ _ _ _ _ h.1 h.2]
      rfl
  · rfl

end leanSphincs.Fast
