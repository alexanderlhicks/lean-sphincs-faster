module

public import Fast.Hashes
public import HashSigTools.Fast.Eight

@[expose] public section

namespace leanSphincs.Fast.Search

open Spec FastKeccak

abbrev Result := Option (Bytes × Nat × List Nat)

/-- The high 16 bytes of R are constant until the low 16-bit counter wraps.
The usual 132-byte input needs Keccak padding in the final rate lane. -/
def template (sk : SecretKey) (m : Bytes) (high : Nat) : Packed :=
  singleInit (padSingle (be 16 high ++ [0, 0] ++ sk.P ++ sk.root ++ FRAME ++ m))

@[inline] def setLow (block : Packed) (low : Nat) : Packed :=
  { block with a02 := (low / 256).toUInt8.toUInt64 |||
    (low.toUInt8.toUInt64 <<< 8) ||| block.a02 }

/-- Digest bytes 20–23 encode the hypertree index. Its top layer is
above two five-bit layers. The FORS indices are irrelevant to this test. -/
def topLeaf (s : Packed) : Nat :=
  let x := (s.a02 >>> 32).toUInt8.toNat
  let y := (s.a02 >>> 40).toUInt8.toNat
  let z := (s.a02 >>> 48).toUInt8.toNat
  let w := (s.a02 >>> 56).toUInt8.toNat
  let index := (256 * (256 * x + y) + z) % 8388608 * 32 + w % 32
  index / 1024 % 262144

def batch (block : Packed) (low : Nat) : Eight Nat :=
  let counters : Eight Nat := ⟨⟨low, low + 1, low + 2, low + 3⟩,
    ⟨low + 4, low + 5, low + 6, low + 7⟩⟩
  (Eight.permute8 (counters.map (setLow block))).map topLeaf

def found (sk : SecretKey) (m : Bytes) (r : Nat) : Result :=
  let R := be N r
  some (R, Id.run (Gen.digest hashes R sk.P sk.root m))

/-- Consume a batch only if all eight trials and the next counter have
the same prefix. On a carry, advance one trial and rebuild the template.
The final short batch uses the reference search with its exact budget. -/
def loop (sk : SecretKey) (m : Bytes) : Nat → Nat → Packed → Result
  | n + 8, r, block =>
    let low := r % 65536
    let bound := 2 ^ sk.b
    if low < 65528 then
      let xs := batch block low
      if xs.lo.a < bound then found sk m r
      else if xs.lo.b < bound then found sk m (r + 1)
      else if xs.lo.c < bound then found sk m (r + 2)
      else if xs.lo.d < bound then found sk m (r + 3)
      else if xs.hi.a < bound then found sk m (r + 4)
      else if xs.hi.b < bound then found sk m (r + 5)
      else if xs.hi.c < bound then found sk m (r + 6)
      else if xs.hi.d < bound then found sk m (r + 7)
      else loop sk m n (r + 8) block
    else if topLeaf (permute (setLow block low)) < bound then found sk m r
    else
      let next := (r + 1) % 2 ^ (8 * N)
      loop sk m (n + 7) next (template sk m (next / 65536))
  | n, r, _ => Id.run (Gen.randomizer hashes sk m n r)

end leanSphincs.Fast.Search

namespace leanSphincs.Fast

open Spec

/-- Full-height keys normally succeed immediately. Avoid speculative
permutations for them, short searches and nonstandard input sizes. -/
def randomizer (sk : SecretKey) (m : Bytes) (limit start : Nat) : Search.Result :=
  if sk.b < 18 ∧ 8 ≤ limit ∧ start < 2 ^ (8 * N) ∧
      N + sk.P.length + sk.root.length + FRAME.length + m.length = 132 then
    Search.loop sk m limit start (Search.template sk m (start / 65536))
  else Id.run (Gen.randomizer hashes sk m limit start)

end leanSphincs.Fast
