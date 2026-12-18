module

public import Fast.Tree
public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace leanSphincs.Fast.Fors

open Spec FastKeccak FastKeccak.Leaf8

/-- Ten SHAKE256 rate blocks contain exactly 17 groups of four 20-byte
secrets. Read the lanes directly, carrying the eleventh state into the next
iteration. No intermediate list of boxed 64-bit words is needed. -/
def prepend17 (bs : Blocks 10) (rest : List (Four Node)) : List (Four Node) :=
  let (a, b, c, d, e, f, g, h, i, j, _) := bs
  ShakeChains.unpackFour a.a00 a.a01 a.a02 a.a03 a.a04 a.a05 a.a06 a.a07 a.a08 a.a09 ::
  ShakeChains.unpackFour a.a10 a.a11 a.a12 a.a13 a.a14 a.a15 a.a16 b.a00 b.a01 b.a02 ::
  ShakeChains.unpackFour b.a03 b.a04 b.a05 b.a06 b.a07 b.a08 b.a09 b.a10 b.a11 b.a12 ::
  ShakeChains.unpackFour b.a13 b.a14 b.a15 b.a16 c.a00 c.a01 c.a02 c.a03 c.a04 c.a05 ::
  ShakeChains.unpackFour c.a06 c.a07 c.a08 c.a09 c.a10 c.a11 c.a12 c.a13 c.a14 c.a15 ::
  ShakeChains.unpackFour c.a16 d.a00 d.a01 d.a02 d.a03 d.a04 d.a05 d.a06 d.a07 d.a08 ::
  ShakeChains.unpackFour d.a09 d.a10 d.a11 d.a12 d.a13 d.a14 d.a15 d.a16 e.a00 e.a01 ::
  ShakeChains.unpackFour e.a02 e.a03 e.a04 e.a05 e.a06 e.a07 e.a08 e.a09 e.a10 e.a11 ::
  ShakeChains.unpackFour e.a12 e.a13 e.a14 e.a15 e.a16 f.a00 f.a01 f.a02 f.a03 f.a04 ::
  ShakeChains.unpackFour f.a05 f.a06 f.a07 f.a08 f.a09 f.a10 f.a11 f.a12 f.a13 f.a14 ::
  ShakeChains.unpackFour f.a15 f.a16 g.a00 g.a01 g.a02 g.a03 g.a04 g.a05 g.a06 g.a07 ::
  ShakeChains.unpackFour g.a08 g.a09 g.a10 g.a11 g.a12 g.a13 g.a14 g.a15 g.a16 h.a00 ::
  ShakeChains.unpackFour h.a01 h.a02 h.a03 h.a04 h.a05 h.a06 h.a07 h.a08 h.a09 h.a10 ::
  ShakeChains.unpackFour h.a11 h.a12 h.a13 h.a14 h.a15 h.a16 i.a00 i.a01 i.a02 i.a03 ::
  ShakeChains.unpackFour i.a04 i.a05 i.a06 i.a07 i.a08 i.a09 i.a10 i.a11 i.a12 i.a13 ::
  ShakeChains.unpackFour i.a14 i.a15 i.a16 j.a00 j.a01 j.a02 j.a03 j.a04 j.a05 j.a06 ::
  ShakeChains.unpackFour j.a07 j.a08 j.a09 j.a10 j.a11 j.a12 j.a13 j.a14 j.a15 j.a16 ::
  rest

def next (bs : Blocks 10) : Packed := bs.2.2.2.2.2.2.2.2.2.2

/-- 15 iterations emit 255 groups. The first ten lanes of the next block supply group 256. -/
def lastGroup (s : Packed) : List (Four Node) :=
  [ShakeChains.unpackFour s.a00 s.a01 s.a02 s.a03 s.a04 s.a05 s.a06 s.a07 s.a08 s.a09]

def squeeze : Nat → Eight Packed → Eight (List (Four Node))
  | 0, states => states.map lastGroup
  | n + 1, states =>
    let bs := squeeze8 10 states
    Eight.zipWith prepend17 bs (squeeze n (bs.map next))

def initial (data : Bytes) : Packed :=
  absorbWithPad Keccak.shakePadFirst (data.length / Keccak.rate)
    (pack (Vector.replicate 25 0)) data

/-- A partial batch can squeeze each remaining tree independently. -/
def blocks : (n : Nat) → Packed → Blocks n
  | 0, s => s
  | n + 1, s => (s, blocks n (permute s))

def single : Nat → Packed → List (Four Node)
  | 0, s => lastGroup s
  | n + 1, s =>
    let bs := blocks 10 s
    prepend17 bs (single n (next bs))

abbrev Entry := Nat × Nat
abbrev Material := Entry × List (Four Node)

/-- Consume the eight streams before squeezing the next batch. -/
@[specialize] def mapDerived {α : Type} (f : Material → α) (input : Nat → Bytes) :
    List Entry → List α
  | a :: b :: c :: d :: e :: f₀ :: g :: h :: rest =>
    let entries : Eight Entry := ⟨⟨a, b, c, d⟩, ⟨e, f₀, g, h⟩⟩
    let states := entries.map fun x ↦ initial (input x.2)
    let ys := Eight.zipWith Prod.mk entries (squeeze 15 states)
    f ys.lo.a :: f ys.lo.b :: f ys.lo.c :: f ys.lo.d ::
      f ys.hi.a :: f ys.hi.b :: f ys.hi.c :: f ys.hi.d :: mapDerived f input rest
  | rest => rest.map fun x ↦ f (x, single 15 (initial (input x.2)))

def derive (input : Nat → Bytes) (entries : List Entry) : List Material :=
  mapDerived id input entries

/-- Serialize only the selected secret, preserving the empty result for
out-of-range indices. -/
def secret : List (Four Node) → Nat → Bytes
  | [], _ => []
  | x :: xs, s =>
    match s with
    | j + 4 => secret xs j
    | _ => writeNode (match s with | 0 => x.a | 1 => x.b | 2 => x.c | _ => x.d)

@[inline] def leafBlocks (template : Packed) (base start : Nat) (xs : Four Node) : Four Packed :=
  let block := fun i ↦ chainBlock template (base + i)
  ⟨block start xs.a, block (start + 1) xs.b,
   block (start + 2) xs.c, block (start + 3) xs.d⟩

def nodes : List (Four Node) → List Node
  | [] => []
  | x :: xs => Chain8.prepend x (nodes xs)

def leaves (template : Packed) (base : Nat) : Nat → List (Four Node) → List Node
  | start, a :: b :: rest =>
    let ys := hashEight ⟨leafBlocks template base start a, leafBlocks template base (start + 4) b⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (leaves template base (start + 8) rest))
  | start, [a] => Chain8.prepend ((permute4 (leafBlocks template base start a)).map digestNode) []
  | _, [] => []

end leanSphincs.Fast.Fors
