module

public import Fast.Wots

@[expose] public section

namespace leanSphincs.Fast

open Spec

def wotsPkFromSig : Bytes → Nat → Nat → Nat → Bytes → Bytes → Id (Option Bytes) :=
  Gen.wotsPkFromSigWith hashes chain

def verifyLayer : Bytes → Nat → Nat → Bytes → Bytes → Id (Option Bytes) :=
  Gen.verifyLayerWith hashes wotsPkFromSig

def verify (pk message signature : Bytes) : Bool :=
  Id.run (Gen.verifyWith hashes verifyLayer pk message signature)

end leanSphincs.Fast
