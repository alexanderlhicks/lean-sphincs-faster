module

public import Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec

/-- A range in the signature buffer. Taking, dropping, and chunking a range reuse the buffer. -/
structure Span where
  buffer : ByteArray
  start : Nat
  size : Nat
  fits : start + size ≤ buffer.size

namespace Span

def ofBytes (bytes : Bytes) : Span :=
  let buffer := bytes.toByteArray
  ⟨buffer, 0, buffer.size, by simp⟩

def toBytes (view : Span) : Bytes :=
  (view.buffer.extract view.start (view.start + view.size)).data.toList

@[inline] def take (view : Span) (n : Nat) : Span :=
  ⟨view.buffer, view.start, min view.size n,
    Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) view.fits⟩

@[inline] def drop (view : Span) (n : Nat) : Span :=
  ⟨view.buffer, view.start + min view.size n, view.size - n, by
    have h := view.fits
    omega⟩

def chunks (view : Span) (width : Nat) : List Span :=
  if view.size = 0 then [] else
    match width with
    | 0 => [view]
    | n + 1 => view.take (n + 1) :: (view.drop (n + 1)).chunks (n + 1)
termination_by view.size
decreasing_by simp only [drop]; omega

@[inline] def byte (view : Span) (i : Nat) : UInt64 :=
  if h : i < view.size then
    (view.buffer.get (view.start + i) (by have fit := view.fits; omega)).toUInt64
  else 0

@[inline] def wordWith (b : Fin 8 → UInt64) : UInt64 :=
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

@[inline] def nodeWith (b : Fin 20 → UInt64) : Node :=
  ⟨wordWith (fun i ↦ b ⟨i.val, by omega⟩),
   wordWith (fun i ↦ b ⟨8 + i.val, by omega⟩),
   b 16 ||| (b 17 <<< 8) ||| (b 18 <<< 16) ||| (b 19 <<< 24)⟩

theorem offset_eq (view : Span) (h : view.start + 20 ≤ USize.size) (i : Fin 20) :
    (USize.ofNat view.start + USize.ofNat i.val).toNat = view.start + i.val := by
  rw [← USize.ofNat_add]
  exact USize.toNat_ofNat_of_lt (by omega : view.start + i.val < USize.size)

@[inline] def fullByte (view : Span) (h : 20 ≤ view.size ∧ view.start + 20 ≤ USize.size)
    (i : Fin 20) : UInt64 :=
  (view.buffer.uget (USize.ofNat view.start + USize.ofNat i.val)
    (by rw [offset_eq view h.2]; have fit := view.fits; omega)).toUInt64

/-- Keep the fallback reader out of the full-node path. -/
@[noinline] def paddedNode (view : Span) : Node :=
  nodeWith (fun i ↦ view.byte i.val)

/-- Check the whole node once. Short spans still read as zero-padded,
and offsets that do not fit a machine word use natural-number indexing. -/
def node (view : @& Span) : Node :=
  if h : 20 ≤ view.size ∧ view.start + 20 ≤ USize.size then nodeWith (view.fullByte h)
  else view.paddedNode

end Span
end leanSphincs.Fast
