module

public import Fast.VerifyCompression
public import Proof.Fast.LeafBatch
public import Proof.Fast.VerifyHeader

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

theorem wotsAt_eq (P : Bytes) (layer tree leaf : Nat) (ends : List Node) :
    wotsAt P layer tree leaf ends = compress P (adrs layer tree WOTS_PK leaf) ends := by
  unfold wotsAt
  split
  · rename_i h
    have hh : (P ++ adrs layer tree WOTS_PK leaf).length = 40 := by simp [h.1, adrs, be_length, N]
    rw [verifyHeader_pk P layer tree WOTS_PK leaf h.1]
    conv => rhs; rw [← wots_eq]
    simp only [wots, hh, h.2, and_self, ↓reduceIte]
  · rfl

theorem forsAt_eq (P : Bytes) (tree keypair : Nat) (roots : List Node) :
    forsAt P tree keypair roots = compress P (adrs 0 tree FORS_ROOTS keypair) roots := by
  unfold forsAt
  split
  · rename_i h
    have hh : (P ++ adrs 0 tree FORS_ROOTS keypair).length = 40 := by simp [h.1, adrs, be_length, N]
    rw [verifyHeader_pk P 0 tree FORS_ROOTS keypair h.1, ← fors_eq P _ roots]
    simp only [fors, hh, h.2, and_self, ↓reduceIte]
  · rfl

end leanSphincs.Fast.VerifyCompression
