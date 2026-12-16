module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

def compress (P addr : Bytes) (nodes : List Node) : Node :=
  let d := Compression.digest (P ++ addr) nodes
  ⟨d[0], d[1], d[2].toUInt16⟩

end leanSphincs.Fast
