module

public import Fast.Hashes

@[expose] public section

namespace leanSphincs.Fast

open Spec

/-- Five big-endian digest bytes hold four consecutive ten-bit FORS indices.
Each group fits in a machine integer on 64-bit targets. -/
@[inline] def forsGroup (d : Bytes) (offset : Nat) (tail : List Nat) : List Nat :=
  let w := toNat ((d.drop offset).take 5)
  w / 2^30 % 1024 :: w / 2^20 % 1024 :: w / 2^10 % 1024 :: w % 1024 :: tail

/-- Digest bytes 20 and 21 hold the seventeenth index in their top ten bits. -/
def forsIndices (d : Bytes) : List Nat :=
  forsGroup d 0 (forsGroup d 5 (forsGroup d 10 (forsGroup d 15 [toNat ((d.drop 20).take 2) / 64 % 1024])))

def digest (R P root m : Bytes) : Nat × List Nat :=
  let d := Id.run (hashes.keccak256 (R ++ (P ++ (root ++ (FRAME ++ m)))))
  let index := toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5
  (index, forsIndices d)

end leanSphincs.Fast
