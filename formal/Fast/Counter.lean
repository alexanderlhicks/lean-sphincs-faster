module

public import Fast.Nodes
public import HashSigTools.Fast.Four

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

@[inline] def prependNibbles (b : UInt8) (tail : List Nat) : List Nat :=
  b.toNat / 16 :: b.toNat % 16 :: tail

def wordNibbles (w : UInt64) (tail : List Nat) : List Nat :=
  prependNibbles w.toUInt8 <| prependNibbles (w >>> 8).toUInt8 <|
  prependNibbles (w >>> 16).toUInt8 <| prependNibbles (w >>> 24).toUInt8 <|
  prependNibbles (w >>> 32).toUInt8 <| prependNibbles (w >>> 40).toUInt8 <|
  prependNibbles (w >>> 48).toUInt8 <| prependNibbles (w >>> 56).toUInt8 tail

/-- The first 18 digest bytes give 36 digits, high nibble first. -/
def digestDigits (d : Keccak.Digest256) : List Nat :=
  wordNibbles d[0] <| wordNibbles d[1] <|
    prependNibbles d[2].toUInt8 (prependNibbles (d[2] >>> 8).toUInt8 [])

def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  digestDigits (keccak256Short (P ++ adrs layer tree ENCODING leaf ++ M ++ counter))

/-- The four big-endian counter bytes start at byte 58, in lane seven. -/
def setCounter (block : Packed) (c : Nat) : Packed :=
  { block with
    a07 := block.a07 |||
      ((c >>> 24).toUInt8.toUInt64 <<< 16) ||| ((c >>> 16).toUInt8.toUInt64 <<< 24) |||
      ((c >>> 8).toUInt8.toUInt64 <<< 32) ||| (c.toUInt8.toUInt64 <<< 40) ||| 0x1000000000000
    a16 := 0x8000000000000000 }

/-- Use the general hash when a caller supplies nonstandard input lengths. -/
def counterTemplate (data : Bytes) : Sum Packed Bytes :=
  if data.length = 58 then .inl (singleInit data.toArray) else .inr data

def counterDigest (template : Sum Packed Bytes) (c : Nat) : Keccak.Digest256 :=
  match template with
  | .inl block => packedDigest (permute (setCounter block c))
  | .inr data => keccak256Short (data ++ be 4 c)

/-- A failed counter needs only the sum of the 36 nibbles. -/
def weights : Array Nat := Array.ofFn fun i : Fin 256 ↦ i.val / 16 + i.val % 16

@[inline] def byteWeight (b : UInt8) : Nat :=
  weights[b.toNat]'(by simpa [weights] using b.toNat_lt)

@[inline] def wordWeight (w : UInt64) : Nat :=
  byteWeight w.toUInt8 + byteWeight (w >>> 8).toUInt8 +
  byteWeight (w >>> 16).toUInt8 + byteWeight (w >>> 24).toUInt8 +
  byteWeight (w >>> 32).toUInt8 + byteWeight (w >>> 40).toUInt8 +
  byteWeight (w >>> 48).toUInt8 + byteWeight (w >>> 56).toUInt8

def digestWeight (d : Keccak.Digest256) : Nat :=
  wordWeight d[0] + wordWeight d[1] + byteWeight d[2].toUInt8 +
    byteWeight (d[2] >>> 8).toUInt8

def counterLoop (template : Sum Packed Bytes) :
    (attempts counter : Nat) → Option (Nat × List Nat)
  | 0, _ => none
  | attempts + 1, counter =>
    let digest := counterDigest template counter
    if digestWeight digest = T then some (counter, digestDigits digest)
    else counterLoop template attempts (counter + 1)

def counterDigest4 (template : Sum Packed Bytes) (c : Nat) : Four Keccak.Digest256 :=
  let counters : Four Nat := ⟨c, c + 1, c + 2, c + 3⟩
  match template with
  | .inl block => (permute4 (counters.map (setCounter block))).map packedDigest
  | .inr _ => counters.map (counterDigest template)

/-- Test up to four WOTS counters, returning the earliest matching digest. -/
def counterLoop4 (template : Sum Packed Bytes) :
    (attempts counter : Nat) → Option (Nat × List Nat)
  | n + 4, c =>
    let ds := counterDigest4 template c
    if digestWeight ds.a = T then some (c, digestDigits ds.a)
    else if digestWeight ds.b = T then some (c + 1, digestDigits ds.b)
    else if digestWeight ds.c = T then some (c + 2, digestDigits ds.c)
    else if digestWeight ds.d = T then some (c + 3, digestDigits ds.d)
    else counterLoop4 template n (c + 4)
  | n, c => counterLoop template n c

def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) (attempts counter : Nat) :
    Option (Nat × List Nat) :=
  counterLoop4 (counterTemplate (P ++ adrs layer tree ENCODING leaf ++ M)) attempts counter

end leanSphincs.Fast
