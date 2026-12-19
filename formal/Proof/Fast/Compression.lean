module

public import Fast.Compression
public import Proof.Fast.Nodes
public import HashSigTools.Proof.Compression

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem compress_eq (P addr : Bytes) (nodes : List Node) :
    writeNode (compress P addr nodes) =
      Gen.th hashes P addr (nodes.flatMap writeNode) := by
  have : compress P addr nodes = hashNode (P ++ addr ++ nodes.flatMap writeNode) := by
    unfold compress hashNode
    rw [Compression.digest_eq]
    rfl
  rw [this]
  exact hashNode_eq P addr _

end leanSphincs.Fast
