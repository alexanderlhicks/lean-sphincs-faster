module

public import Fast.SingleBlock
public import Scheme.Core.Reference

@[expose] public section

namespace leanSphincs.Fast

open Spec

/-- Keccak's single-block path handles short hashes and falls back to the array sponge. -/
def hashes : Hashes Id :=
  ⟨fun x => Keccak.digestBytes (FastKeccak.keccak256Short x),
    fun x n => (Id.run (Keccak.shake256With FastKeccak.keccakF1600 x n)).toList⟩

def verify (publicKey message signature : Bytes) : Bool :=
  Id.run (Gen.verify hashes publicKey message signature)

end leanSphincs.Fast
