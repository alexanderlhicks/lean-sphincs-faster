module

public import Proof.MultiUser.Infrastructure.Average
public import Proof.MultiUser.Cover.Covered
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Fewer users

The largest covered fraction among `N` users grows with `N`: the keys of more users contain the
keys of fewer. So a bound for `2^ν` users is a bound for every smaller number of users.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

variable {α β : Type} [Fintype α] [Fintype β]

/-- The average of a function of the first component. -/
theorem average_fst [Nonempty β] (f : α → ℝ≥0∞) :
    average (fun x : α × β => f x.1) = average f := by
  unfold average
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_comm (Fintype.card α : ℝ≥0∞)]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (ENNReal.natCast_ne_top _)

variable {S : Type} [Fintype S] (covers : List S → S → Prop)

/-- **Fewer users cover less**: the keys of `N'` users contain the keys of `N ≤ N'` users. -/
theorem coverMax_mono_users [Nonempty S] (h b r : ℕ) {N N' : ℕ} (hN : N ≤ N') :
    coverMax covers h b N r ≤ coverMax covers h b N' r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, by positivity⟩⟩
  unfold coverMax
  rw [← average_equiv (Fin.appendEquiv N k)
    (fun digests : Fin (N + k) → Fin r → Fin (2 ^ b) × S =>
      ⨆ user, coveredFraction covers h b (List.ofFn (digests user))),
    ← average_fst (β := Fin k → Fin r → Fin (2 ^ b) × S)
      (fun digests : Fin N → Fin r → Fin (2 ^ b) × S =>
        ⨆ user, coveredFraction covers h b (List.ofFn (digests user)))]
  refine average_mono fun x => iSup_le fun user => ?_
  refine le_iSup_of_le (Fin.castAdd k user) (le_of_eq ?_)
  simp [Fin.appendEquiv]

end leanSphincs.MultiUser.Cover

end
