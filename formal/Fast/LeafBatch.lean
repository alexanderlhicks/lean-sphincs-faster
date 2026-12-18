module

public import Fast.Wots

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak

/-- Eight WOTS leaves. Each leaf advances its chains eight at a time through
`wotsPkNode`; packing SHAKE and compression across leaves awaits a 42-byte
header layout. -/
def run8 (P S : Bytes) (layer tree : Nat) (leaves : Eight Nat) : Eight Node :=
  leaves.map (wotsPkNode P S layer tree)

/-- Preserve the actual leaf indices, including the offset of a parallel chunk. -/
def generate (P S : Bytes) (layer tree : Nat) : List Nat → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := run8 P S layer tree ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (generate P S layer tree rest))
  | rest => rest.map (wotsPkNode P S layer tree)

end leanSphincs.Fast.LeafBatch
