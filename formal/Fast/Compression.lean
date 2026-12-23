module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- The 42-byte header leaves 20-byte nodes off lane boundaries, so this hashes the serialized bytes. -/
def compress (P addr : Bytes) (nodes : List Node) : Node :=
  hashNode (P ++ addr ++ nodes.flatMap writeNode)

end leanSphincs.Fast
