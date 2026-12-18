module

public import Fast.LeafBatch
public import Proof.Fast.Wots

@[expose] public section

namespace leanSphincs.Fast.LeafBatch

open Spec FastKeccak

theorem run8_eq (P S : Bytes) (layer tree : Nat) (xs : Eight Nat) :
    run8 P S layer tree xs = xs.map (wotsPkNode P S layer tree) := rfl

theorem generate_eq (P S : Bytes) (layer tree : Nat) (xs : List Nat) :
    generate P S layer tree xs = xs.map (wotsPkNode P S layer tree) := by
  induction xs using generate.induct P S layer tree with
  | case1 a b c d e f g h rest ih => rw [generate, run8_eq, ih]; rfl
  | case2 rest h => rw [generate.eq_2 _ _ _ _ _ h]

end leanSphincs.Fast.LeafBatch
