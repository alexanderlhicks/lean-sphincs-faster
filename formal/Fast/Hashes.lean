module

public import Fast.SingleBlock
public import HashSigTools.Fast.Shake
public import Scheme.Core.Reference

@[expose] public section

namespace leanSphincs.Fast

def wordBytes (word : UInt64) : Spec.Bytes :=
  [word.toUInt8, (word >>> 8).toUInt8, (word >>> 16).toUInt8, (word >>> 24).toUInt8,
    (word >>> 32).toUInt8, (word >>> 40).toUInt8, (word >>> 48).toUInt8, (word >>> 56).toUInt8]

def digestBytes (digest : Keccak.Digest256) : Spec.Bytes := digest.toList.flatMap wordBytes

/-- Keccak's single-block path handles short hashes and falls back to the array sponge. -/
def hashes : Spec.Hashes Id :=
  ⟨fun x => digestBytes (FastKeccak.keccak256Short x),
    fun x n => (FastKeccak.shake256 x n).toList⟩

end leanSphincs.Fast
