module

public import Fast.Signature
public import Proof.Fast.Nodes
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

set_option maxHeartbeats 1500000 in
private theorem readWord_byte (data : Array UInt8) (start i : Nat) (hi : i < 8) :
    ((readWord data start >>> (8 * i).toUInt64).toUInt8) = (data[start + i]?).getD 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;>
    simp [readWord, byte, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem getWordByte (data : Bytes) (off j : Nat) (hj : j < 8)
    (ho : off + j < data.length) :
    (wordBytes (readWord data.toArray off))[j]'(by simpa [wordBytes_eq, Keccak.wordBytes] using hj) =
      data[off + j] := by
  simpa [wordBytes_eq, Keccak.wordBytes, Nat.mul_comm, List.getElem?_eq_getElem ho] using
    readWord_byte data.toArray off j hj

set_option maxHeartbeats 1000000 in
theorem writeNode_readNode (data : Bytes) (h : data.length = N) :
    writeNode (readNode data) = data := by
  have hn : data.length = 18 := h
  have hl (x : UInt64) : (wordBytes x).length = 8 := by simp [wordBytes_eq, Keccak.wordBytes]
  apply List.ext_getElem (by rw [writeNode_length, h])
  intro i hi hdata
  simp only [writeNode, readNode]
  rw [List.getElem_append]
  split <;> rename_i hh
  · rw [List.getElem_append]
    split <;> rename_i hi'
    · simpa only [Nat.zero_add] using getWordByte data 0 i (by rwa [hl] at hi') (by simpa)
    · simp only [List.length_append, hl] at hh hi'
      simp only [hl]
      have he : 8 + (i - 8) = i := by omega
      simpa only [he] using getWordByte data 8 (i - 8) (by omega) (by omega)
  · rw [List.length_append, hl, hl] at hh
    simp only [List.length_append, hl, upperByte, UInt64.toUInt8_toUInt16]
    have hi' : i = 16 ∨ i = 17 := by omega
    rcases hi' with rfl | rfl
    · change (readWord data.toArray 16).toUInt8 = data[16]
      simpa [wordBytes_eq, Keccak.wordBytes] using getWordByte data 16 0 (by decide) (by omega)
    · change (readWord data.toArray 16 >>> 8).toUInt8 = data[17]
      simpa [wordBytes_eq, Keccak.wordBytes] using getWordByte data 16 1 (by decide) (by omega)

namespace Span

theorem toBytes_eq (v : Span) :
    v.toBytes = (v.buffer.data.toList.drop v.start).take v.size := by
  simp [toBytes, ByteArray.data_extract]

@[simp] theorem toBytes_length (v : Span) : v.toBytes.length = v.size := by
  rw [toBytes_eq, List.length_take, List.length_drop, Array.length_toList]
  have hv := v.fits
  change v.start + v.size ≤ v.buffer.data.size at hv
  omega

@[simp] theorem ofBytes_toBytes (data : Bytes) : (ofBytes data).toBytes = data := by
  rw [toBytes_eq]
  simp only [ofBytes, List.data_toByteArray, List.size_toByteArray, List.drop_zero, List.toList_toArray, List.take_length]

@[simp] theorem take_toBytes (v : Span) (n : Nat) : (v.take n).toBytes = v.toBytes.take n := by
  simp only [toBytes_eq, take, List.take_take]
  rw [Nat.min_comm v.size n]

@[simp] theorem drop_toBytes (v : Span) (n : Nat) : (v.drop n).toBytes = v.toBytes.drop n := by
  simp only [toBytes_eq, drop, List.drop_take, List.drop_drop]
  by_cases hn : n ≤ v.size
  · rw [Nat.min_eq_right hn, Nat.add_comm]
  · have : v.size - n = 0 := by omega
    simp [this]

private theorem byte_eq (v : Span) (i : Nat) : v.byte i = FastKeccak.byte v.toBytes.toArray i := by
  rw [FastKeccak.byte_list]
  unfold byte
  split
  · rename_i h
    unfold toBytes
    have hi : i < (v.buffer.extract v.start (v.start + v.size)).data.toList.length := by
      change i < v.toBytes.length
      simpa
    rw [List.getElem?_eq_getElem hi]
    simp [ByteArray.data_extract, ByteArray.get]
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    rfl

private theorem nodeWith_eq (v : Span) :
    v.node = nodeWith (fun i ↦ v.byte i.val) := by
  unfold node
  split
  · rename_i h
    congr 1
    funext i
    unfold fullByte byte
    rw [dite_eq_left (by omega : i.val < v.size)]
    change (v.buffer.get _ _).toUInt64 = _
    congr 2
    exact offset_eq v h.2 i
  · rfl

theorem node_eq (v : Span) : v.node = readNode v.toBytes := by
  rw [nodeWith_eq]
  simp only [nodeWith, wordWith, readNode, byte_eq, readWord]
  simp only [Nat.add_zero, UInt64.shiftLeft_zero]
  congr 1
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.shiftLeft_eq'] <;> rfl

theorem writeNode_node (v : Span) (h : v.size = N) : writeNode v.node = v.toBytes := by
  rw [node_eq, writeNode_readNode _ (by simpa)]

theorem chunks_toBytes (v : Span) (n : Nat) :
    (v.chunks n).map toBytes = Spec.chunks v.toBytes n := by
  rw [Span.chunks.eq_def]
  cases hx : v.toBytes with
  | nil =>
    have : v.size = 0 := by rw [← toBytes_length, hx]; rfl
    simp [this, Spec.chunks]
  | cons x xs =>
    have h : v.size ≠ 0 := by rw [← toBytes_length, hx]; simp
    rw [ite_eq_right (fun he ↦ (h he).elim)]
    cases n with
    | zero => simp [Spec.chunks, hx]
    | succ n =>
      rw [List.map_cons, chunks_toBytes (v.drop (n + 1)) (n + 1), take_toBytes, drop_toBytes, hx,
        List.take_succ_cons, List.drop_succ_cons, Spec.chunks]
termination_by v.size
decreasing_by simp only [drop]; omega

theorem chunk_size (v : Span) (n count : Nat) (hn : 0 < n) (hv : v.size = count * n)
    (part : Span) (hp : part ∈ v.chunks n) : part.size = n := by
  induction count generalizing v with
  | zero =>
    have : v.size = 0 := by simpa using hv
    simp [Span.chunks.eq_def, this] at hp
  | succ count ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_mul] at hv
      have h : v.size ≠ 0 := by omega
      rw [Span.chunks.eq_def, ite_eq_right (fun he ↦ (h he).elim), List.mem_cons] at hp
      rcases hp with rfl | hp
      · change min v.size (n + 1) = n + 1
        omega
      · exact ih (v.drop (n + 1)) (by change v.size - (n + 1) = count * (n + 1); omega) hp

end Span
end leanSphincs.Fast
