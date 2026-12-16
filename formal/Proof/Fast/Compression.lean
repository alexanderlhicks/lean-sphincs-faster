module

public import Fast.Compression
public import HashSigTools.Proof.Compression
public import Proof.Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem compress_eq (P addr : Bytes) (nodes : List Node) :
    writeNode (compress P addr nodes) =
      Gen.th hashes P addr (nodes.flatMap writeNode) := by
  unfold compress
  rw [Compression.digest_eq]
  exact hashNode_eq P addr _

end leanSphincs.Fast
