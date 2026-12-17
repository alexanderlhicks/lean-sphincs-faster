module

public import Fast.Tree

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

/-- Pack the 18-byte public seed and 14-byte address prefix directly.
The eight-byte tree address straddles lanes two and three.
The domain byte and big-endian key-pair index finish the fourth lane. -/
def verifyHeader (P : Bytes) (layer tree kind keypair : Nat) : Packed :=
  if P.length = N then
    let (a, rest) := popWord P
    let (b, tail) := popWord rest
    let c := (tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8) |||
      (layer.toUInt8.toUInt64 <<< 16) ||| ((tree >>> 56).toUInt8.toUInt64 <<< 24) |||
      ((tree >>> 48).toUInt8.toUInt64 <<< 32) ||| ((tree >>> 40).toUInt8.toUInt64 <<< 40) |||
      ((tree >>> 32).toUInt8.toUInt64 <<< 48) ||| ((tree >>> 24).toUInt8.toUInt64 <<< 56)
    let d := (tree >>> 16).toUInt8.toUInt64 ||| ((tree >>> 8).toUInt8.toUInt64 <<< 8) |||
      (tree.toUInt8.toUInt64 <<< 16) ||| (kind.toUInt8.toUInt64 <<< 24) ||| counterLane keypair
    ⟨a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else singleInit (treePrefix P layer tree kind keypair).toArray

end leanSphincs.Fast
