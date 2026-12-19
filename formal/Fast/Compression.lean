module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- Absorb the 42-byte header and an even number of nodes lane by lane, without serializing them.
Other shapes take the byte sponge. -/
def compress (P addr : Bytes) (nodes : List Node) : Node :=
  let d := Compression.digest (P ++ addr) nodes
  ⟨d[0], d[1], d[2] &&& 0xFFFFFFFF⟩

end leanSphincs.Fast
