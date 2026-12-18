module

public import Fast.Nodes
public import HashSigTools.Fast.Chain8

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

/-- The first 20 digest bytes give 40 digits, high nibble first. -/
def digestDigits (d : Keccak.Digest256) : List Nat :=
  wordNibbles d[0] <| wordNibbles d[1] <|
    prependNibbles d[2].toUInt8 <| prependNibbles (d[2] >>> 8).toUInt8 <|
    prependNibbles (d[2] >>> 16).toUInt8 (prependNibbles (d[2] >>> 24).toUInt8 [])

def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  digestDigits (keccak256Short (P ++ adrs layer tree ENCODING leaf ++ M ++ counter))

/-- The four big-endian counter bytes are input bytes 62–65: the first two end lane 7 and the
last two start lane 8, followed by the first padding byte. -/
def setCounter (block : Packed) (c : Nat) : Packed :=
  { block with
    a07 := block.a07 |||
      ((c >>> 24).toUInt8.toUInt64 <<< 48) ||| ((c >>> 16).toUInt8.toUInt64 <<< 56)
    a08 := block.a08 |||
      (c >>> 8).toUInt8.toUInt64 ||| (c.toUInt8.toUInt64 <<< 8) ||| 0x10000
    a16 := 0x8000000000000000 }

/-- Use the general hash when a caller supplies nonstandard input lengths. -/
def counterTemplate (data : Bytes) : Sum Packed Bytes :=
  if data.length = 62 then .inl (singleInit data.toArray) else .inr data

def counterDigest (template : Sum Packed Bytes) (c : Nat) : Keccak.Digest256 :=
  match template with
  | .inl block => packedDigest (permute (setCounter block c))
  | .inr data => keccak256Short (data ++ be 4 c)

/-- A failed counter needs only the sum of the 40 nibbles. -/
def weights : Array Nat := Array.ofFn fun i : Fin 256 ↦ i.val / 16 + i.val % 16

@[inline] def byteWeight (b : UInt8) : UInt16 :=
  UInt16.ofNat <| weights[b.toNat]'(by simpa [weights] using b.toNat_lt)

@[inline] def wordWeight (w : UInt64) : UInt16 :=
  byteWeight w.toUInt8 + byteWeight (w >>> 8).toUInt8 +
  byteWeight (w >>> 16).toUInt8 + byteWeight (w >>> 24).toUInt8 +
  byteWeight (w >>> 32).toUInt8 + byteWeight (w >>> 40).toUInt8 +
  byteWeight (w >>> 48).toUInt8 + byteWeight (w >>> 56).toUInt8

/-- The sum of 40 base-16 digits is at most 600. -/
def laneWeight (a b c : UInt64) : Nat :=
  (wordWeight a + wordWeight b + byteWeight c.toUInt8 + byteWeight (c >>> 8).toUInt8 +
    byteWeight (c >>> 16).toUInt8 + byteWeight (c >>> 24).toUInt8).toNat

def digestWeight (d : Keccak.Digest256) : Nat :=
  laneWeight d[0] d[1] d[2]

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

/-- Failed trials only need three digest lanes. Recompute the winning
digest once instead of allocating eight digest vectors per iteration. -/
def counterWeights8 (block : Packed) (c : Nat) : Eight Nat :=
  let cs : Eight Nat := ⟨⟨c, c + 1, c + 2, c + 3⟩, ⟨c + 4, c + 5, c + 6, c + 7⟩⟩
  (Eight.permute8 (cs.map (setCounter block))).map fun s ↦ laneWeight s.a00 s.a01 s.a02

def counterHit (block : Packed) (c : Nat) : Option (Nat × List Nat) :=
  some (c, digestDigits (counterDigest (.inl block) c))

def counterLoop8 (block : Packed) : Nat → Nat → Option (Nat × List Nat)
  | n + 8, c =>
    let ws := counterWeights8 block c
    if ws.lo.a = T then counterHit block c
    else if ws.lo.b = T then counterHit block (c + 1)
    else if ws.lo.c = T then counterHit block (c + 2)
    else if ws.lo.d = T then counterHit block (c + 3)
    else if ws.hi.a = T then counterHit block (c + 4)
    else if ws.hi.b = T then counterHit block (c + 5)
    else if ws.hi.c = T then counterHit block (c + 6)
    else if ws.hi.d = T then counterHit block (c + 7)
    else counterLoop8 block n (c + 8)
  | n, c => counterLoop4 (.inl block) n c

def runCounter (t : Sum Packed Bytes) (attempts counter : Nat) : Option (Nat × List Nat) :=
  match t with
  | .inl block =>
    if Chain8.eightChains then counterLoop8 block attempts counter else counterLoop4 t attempts counter
  | .inr _ => counterLoop4 t attempts counter

def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) (attempts counter : Nat) :
    Option (Nat × List Nat) :=
  runCounter (counterTemplate (P ++ adrs layer tree ENCODING leaf ++ M)) attempts counter

end leanSphincs.Fast
