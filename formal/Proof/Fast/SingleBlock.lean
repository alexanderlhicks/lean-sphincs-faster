module

public import Fast.SingleBlock

@[expose] public section

open leanSphincs.Reference
namespace FastKeccak

private theorem byteRange : List.range 8 = [0,1,2,3,4,5,6,7] := rfl

theorem readWord_eq (bytes : Array UInt8) (i : Nat) :
    readWord bytes (8 * i) = littleEndianLaneArray bytes i := by
  simp [readWord, byte, littleEndianLaneArray, byteRange]

theorem padSingle_eq (data : List UInt8) :
    padSingle data = (Keccak.padBlock Keccak.padFirst data).toArray := by
  unfold padSingle Keccak.padBlock Keccak.rate
  rw [← List.toArray_replicate, List.append_toArray, List.modify_toArray, List.modify_toArray]

private theorem singleLane0 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[0] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[0] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane1 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[1] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[1] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane2 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[2] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[2] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane3 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[3] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[3] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane4 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[4] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[4] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane5 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[5] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[5] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane6 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[6] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[6] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane7 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[7] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[7] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane8 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[8] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[8] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane9 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[9] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[9] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane10 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[10] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[10] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane11 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[11] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[11] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane12 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[12] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[12] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane13 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[13] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[13] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane14 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[14] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[14] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane15 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[15] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[15] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane16 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[16] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[16] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane17 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[17] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[17] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane18 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[18] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[18] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane19 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[19] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[19] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane20 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[20] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[20] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane21 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[21] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[21] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane22 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[22] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[22] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane23 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[23] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[23] := by
  simp [singleInit, unpack, ← readWord_eq]

private theorem singleLane24 (bytes : Array UInt8) :
    (unpack (singleInit bytes))[24] =
      (Vector.ofFn (fun j : Fin 25 => if j.val < 17 then littleEndianLaneArray bytes j else 0))[24] := by
  simp [singleInit, unpack, ← readWord_eq]

theorem singleInit_eq (bytes : Array UInt8) :
    unpack (singleInit bytes) =
      Vector.ofFn (fun i : Fin 25 =>
        if i.val < 17 then littleEndianLaneArray bytes i else 0) := by
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact singleLane0 bytes
  · exact singleLane1 bytes
  · exact singleLane2 bytes
  · exact singleLane3 bytes
  · exact singleLane4 bytes
  · exact singleLane5 bytes
  · exact singleLane6 bytes
  · exact singleLane7 bytes
  · exact singleLane8 bytes
  · exact singleLane9 bytes
  · exact singleLane10 bytes
  · exact singleLane11 bytes
  · exact singleLane12 bytes
  · exact singleLane13 bytes
  · exact singleLane14 bytes
  · exact singleLane15 bytes
  · exact singleLane16 bytes
  · exact singleLane17 bytes
  · exact singleLane18 bytes
  · exact singleLane19 bytes
  · exact singleLane20 bytes
  · exact singleLane21 bytes
  · exact singleLane22 bytes
  · exact singleLane23 bytes
  · exact singleLane24 bytes

theorem pack_unpack (a : Packed) : pack (unpack a) = a := by
  cases a
  rfl

private theorem vectorDigest_unpack (state : Packed) :
    vectorDigest (unpack state) = packedDigest state := rfl

private theorem absorbZero_eq (data : List UInt8) :
    Id.run (absorbArray keccakF1600 Keccak.padFirst 0 (Vector.replicate 25 0) data) =
      keccakF1600 (unpack (singleInit (padSingle data))) := by
  unfold absorbArray absorbBlockArray
  apply congrArg keccakF1600
  rw [singleInit_eq, padSingle_eq]
  apply congrArg Vector.ofFn
  funext i
  simp [Keccak.lane, Array.getD_eq_getD_getElem?]

theorem singleDigest_eq (data : List UInt8) (h : data.length < Keccak.rate) :
    singleDigest data = Id.run (keccak256Array keccakF1600 data) := by
  have hn : data.length / Keccak.rate = 0 := Nat.div_eq_of_lt h
  change singleDigest data =
    vectorDigest (Id.run (absorbArray keccakF1600 Keccak.padFirst
      (data.length / Keccak.rate) (Vector.replicate 25 0) data))
  rw [hn, absorbZero_eq]
  unfold singleDigest keccakF1600
  rw [pack_unpack, vectorDigest_unpack]

theorem keccak256Short_eq (data : List UInt8) :
    keccak256Short data = Id.run (keccak256Array keccakF1600 data) := by
  unfold keccak256Short
  split
  · exact singleDigest_eq _ ‹_›
  · rfl

end FastKeccak
