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

def word (view : Span) (i : Nat) : UInt64 :=
  view.byte i ||| (view.byte (i + 1) <<< 8) ||| (view.byte (i + 2) <<< 16) |||
    (view.byte (i + 3) <<< 24) ||| (view.byte (i + 4) <<< 32) |||
    (view.byte (i + 5) <<< 40) ||| (view.byte (i + 6) <<< 48) ||| (view.byte (i + 7) <<< 56)

def node (view : Span) : Node :=
  ⟨view.word 0, view.word 8, (view.byte 16 ||| (view.byte 17 <<< 8)).toUInt16⟩

end Span
end leanSphincs.Fast
