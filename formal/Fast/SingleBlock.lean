module

public import Fast.Absorb

@[expose] public section

open leanSphincs
namespace FastKeccak

def byte (bytes : Array UInt8) (i : Nat) : UInt64 :=
  (bytes.getD i 0).toUInt64

def readWord (bytes : Array UInt8) (offset : Nat) : UInt64 :=
  (byte bytes (offset + 0) <<< 0) |||
  (byte bytes (offset + 1) <<< 8) |||
  (byte bytes (offset + 2) <<< 16) |||
  (byte bytes (offset + 3) <<< 24) |||
  (byte bytes (offset + 4) <<< 32) |||
  (byte bytes (offset + 5) <<< 40) |||
  (byte bytes (offset + 6) <<< 48) |||
  (byte bytes (offset + 7) <<< 56)

def padSingle (data : List UInt8) : Array UInt8 :=
  let block := data.toArray ++ Array.replicate (136 - data.length) 0
  let block := block.modify data.length (· ^^^ Keccak.padFirst)
  block.modify 135 (· ^^^ Keccak.padLast)

@[inline] def loadBlock (word : Nat → UInt64) : Packed :=
  ⟨
    word 0, word 8, word 16, word 24, word 32, word 40, word 48, word 56, word 64,
    word 72, word 80, word 88, word 96, word 104, word 112, word 120, word 128, 0, 0, 0,
    0, 0, 0, 0, 0
  ⟩

def singleInit (bytes : Array UInt8) : Packed := loadBlock (readWord bytes)

/-- Inputs shorter than 128 bytes leave the final rate lane free for the last padding byte. -/
def sparseInit (data : List UInt8) : Packed :=
  let bytes := data.toArray.push Keccak.padFirst
  loadBlock fun offset ↦
    if offset = 128 then 0x8000000000000000
    else if offset < bytes.size then readWord bytes offset else 0

def vectorDigest (s : KeccakState) : Keccak.Digest256 :=
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

def packedDigest (s : Packed) : Keccak.Digest256 :=
  #v[s.a00, s.a01, s.a02, s.a03]

def singleDigest (data : List UInt8) : Keccak.Digest256 :=
  packedDigest (permute (singleInit (padSingle data)))

def keccak256Short (data : List UInt8) : Keccak.Digest256 :=
  let size := data.length
  if size < 128 then packedDigest (permute (sparseInit data))
  else if size < Keccak.rate then singleDigest data
  else Id.run (keccak256Array keccakF1600 data)


end FastKeccak
