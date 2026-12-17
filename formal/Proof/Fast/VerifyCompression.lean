module

public import Fast.VerifyCompression
public import Proof.Fast.LeafBatch

@[expose] public section

namespace leanSphincs.Fast.VerifyCompression

open Spec FastKeccak FastKeccak.Leaf8

private theorem group (n : Nat) (xs : List Node) (h : xs.length = n + 8) :
    ∃ (g : Eight Node) (rest : List Node),
      xs = Chain8.prepend g.lo (Chain8.prepend g.hi rest) ∧ rest.length = n := by
  iterate 8
    cases xs
    · simp at h
    rename_i xs
  rename_i a b c d e f g i
  exact ⟨⟨⟨a, b, c, d⟩, ⟨e, f, g, i⟩⟩, xs, rfl, by simpa using h⟩

set_option maxRecDepth 8192 in
theorem wots_eq (P addr : Bytes) (ends : List Node) :
    wots P addr ends = compress P addr ends := by
  unfold wots
  dsimp only
  split
  · rename_i h
    obtain ⟨hh, hn⟩ := h
    unfold compress Compression.digest
    rw [ite_eq_left ⟨hh, by rw [hn]⟩]
    obtain ⟨a, r, rfl, ha⟩ := group 28 ends hn
    obtain ⟨b, r, rfl, hb⟩ := group 20 r ha
    obtain ⟨c, r, rfl, hc⟩ := group 12 r hb
    obtain ⟨d, r, rfl, hd⟩ := group 4 r hc
    iterate 4
      cases r
      · simp at hd
      rename_i r
    simp at hd
    subst r
    rfl
  · rfl

set_option maxRecDepth 8192 in
theorem fors_eq (P addr : Bytes) (roots : List Node) :
    fors P addr roots = compress P addr roots := by
  unfold fors
  dsimp only
  split
  · rename_i h
    obtain ⟨hh, hn⟩ := h
    unfold compress Compression.digest
    rw [ite_eq_left ⟨hh, by rw [hn]⟩]
    obtain ⟨a, r, rfl, ha⟩ := group 8 roots hn
    obtain ⟨b, r, rfl, hb⟩ := group 0 r ha
    rw [List.eq_nil_of_length_eq_zero hb]
    rfl
  · rfl

end leanSphincs.Fast.VerifyCompression
