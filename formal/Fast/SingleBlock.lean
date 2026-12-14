module

public import Fast.Absorb

@[expose] public section

open leanSphincs.Reference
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

def singleInit (bytes : Array UInt8) : Packed :=
  ⟨
    readWord bytes 0, readWord bytes 8, readWord bytes 16, readWord bytes 24, readWord bytes 32,
    readWord bytes 40, readWord bytes 48, readWord bytes 56, readWord bytes 64, readWord bytes 72,
    readWord bytes 80, readWord bytes 88, readWord bytes 96, readWord bytes 104, readWord bytes 112,
    readWord bytes 120, readWord bytes 128, 0, 0, 0,
    0, 0, 0, 0, 0
  ⟩

def vectorDigest (s : KeccakState) : Keccak.Digest256 :=
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

def packedDigest (s : Packed) : Keccak.Digest256 :=
  #v[s.a00, s.a01, s.a02, s.a03]

def singleDigest (data : List UInt8) : Keccak.Digest256 :=
  packedDigest (permute (singleInit (padSingle data)))

def keccak256Short (data : List UInt8) : Keccak.Digest256 :=
  if data.length < Keccak.rate then singleDigest data
  else Id.run (keccak256Array keccakF1600 data)


end FastKeccak
