module

public import Proof.MultiUser.Cover.Covered

@[expose] public section

/-!
# The cover relation of FORS

It is monotone in the opened selections, and nothing is covered before the first signature.
-/

namespace leanSphincs.MultiUser

theorem Fors.covers_mono {k a : ℕ} (L L' : List (Fin k → Fin (2 ^ a))) (s : Fin k → Fin (2 ^ a))
    (hsub : L ⊆ L') (h : Fors.Covers L s) : Fors.Covers L' s := fun κ =>
  let ⟨t, ht, heq⟩ := h κ
  ⟨t, hsub ht, heq⟩

theorem Fors.not_covers_nil {k a : ℕ} (hk : 0 < k) (s : Fin k → Fin (2 ^ a)) :
    ¬ Fors.Covers [] s := fun h => by
  obtain ⟨t, ht, -⟩ := h ⟨0, hk⟩
  simp at ht

end leanSphincs.MultiUser

end
