module

public import Proof.MultiUser.Cover.Mixing

@[expose] public section

/-!
# The bound from the levels of an instance

The level of an instance is the number `ℓ` of signatures on it. `coverMax_le` asks for two means
at one instance. Each is a binomial mixture over the levels: the levels up to `L` enter with
bounds `P ℓ` on their probabilities and bounds on the means at `ℓ` uniform selections, the
levels above `L` with a bound `T` on their total probability.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

/-- A mean at one instance from its levels. -/
theorem instanceMean_le_levels [Nonempty I] [Nonempty S] (r L : ℕ) (φ : List S → ℝ) (i : I)
    (hφ : ∀ O, 0 ≤ φ O) {c : ℝ} (hc : ∀ O, φ O ≤ c) (u P : ℕ → ℝ) (T : ℝ)
    (hu : ∀ ℓ ≤ L, selectionMean ℓ φ ≤ u ℓ)
    (hP : ∀ ℓ ≤ L, binomialWeight (Fintype.card I) r ℓ ≤ P ℓ)
    (hT : ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), binomialWeight (Fintype.card I) r ℓ ≤ T) :
    instanceMean r φ i ≤ ∑ ℓ ∈ Finset.range (L + 1), P ℓ * u ℓ + T * c := by
  have hW := fun ℓ => binomialWeight_nonneg (M := Fintype.card I) Fintype.card_pos r ℓ
  have hsM : ∀ ℓ, 0 ≤ selectionMean ℓ φ := fun ℓ => mean_nonneg fun _ => hφ _
  have hsMc : ∀ ℓ, selectionMean ℓ φ ≤ c := fun ℓ => mean_le_of_le fun _ => hc _
  have hc0 : 0 ≤ c := (hφ []).trans (hc [])
  rw [instanceMean_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun ℓ => ℓ ≤ L)]
  refine add_le_add ?_ ?_
  · calc ∑ ℓ ∈ (Finset.range (r + 1)).filter (fun ℓ => ℓ ≤ L),
          binomialWeight (Fintype.card I) r ℓ * selectionMean ℓ φ
        ≤ ∑ ℓ ∈ (Finset.range (r + 1)).filter (fun ℓ => ℓ ≤ L), P ℓ * u ℓ :=
          Finset.sum_le_sum fun ℓ hℓ =>
            mul_le_mul (hP ℓ (Finset.mem_filter.mp hℓ).2) (hu ℓ (Finset.mem_filter.mp hℓ).2)
              (hsM ℓ) ((hW ℓ).trans (hP ℓ (Finset.mem_filter.mp hℓ).2))
      _ ≤ ∑ ℓ ∈ Finset.range (L + 1), P ℓ * u ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hℓ).2))
            (fun ℓ hℓ _ =>
              have hle : ℓ ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              mul_nonneg ((hW ℓ).trans (hP ℓ hle)) ((hsM ℓ).trans (hu ℓ hle)))
  · have hset : (Finset.range (r + 1)).filter (fun ℓ => ¬ ℓ ≤ L) =
        Finset.Ico (L + 1) (r + 1) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset]
    calc ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1),
          binomialWeight (Fintype.card I) r ℓ * selectionMean ℓ φ
        ≤ ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), binomialWeight (Fintype.card I) r ℓ * c :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hsMc ℓ) (hW ℓ)
      _ = (∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), binomialWeight (Fintype.card I) r ℓ) * c :=
          (Finset.sum_mul ..).symm
      _ ≤ T * c := mul_le_mul_of_nonneg_right hT hc0

theorem instanceMean_sub_one [Nonempty I] [Nonempty S] (r : ℕ) (φ : List S → ℝ) (i : I) :
    instanceMean r (fun O => φ O - 1) i = instanceMean r φ i - 1 := by
  simp only [instanceMean, mean_sub, mean_const]

/-- **The largest covered fraction among `N` users, from the levels of an instance.** -/
theorem coverMax_le_of_levels [Nonempty S] (covers : List S → S → Prop)
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s) (h b N r L : ℕ) (θ t : ℝ)
    (hθ : 0 ≤ θ) (ht : 0 < t) (u v P : ℕ → ℝ) (T : ℝ)
    (hu : ∀ ℓ ≤ L,
      selectionMean ℓ (fun O => Real.exp (t * min (instanceFraction covers O) θ) - 1) ≤ u ℓ)
    (hv : ∀ ℓ ≤ L, selectionMean ℓ (fun O => max (instanceFraction covers O - θ) 0) ≤ v ℓ)
    (hP : ∀ ℓ ≤ L, binomialWeight (2 ^ b) r ℓ ≤ P ℓ)
    (hT : ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), binomialWeight (2 ^ b) r ℓ ≤ T) :
    coverMax covers h b N r ≤ ENNReal.ofReal
      (((Real.log N + 2 ^ b * (∑ ℓ ∈ Finset.range (L + 1), P ℓ * u ℓ +
          T * (Real.exp (t * θ) - 1))) / t +
        N * (2 ^ b * (∑ ℓ ∈ Finset.range (L + 1), P ℓ * v ℓ + T))) / 2 ^ h) := by
  have hcard : Fintype.card (Fin (2 ^ b)) = 2 ^ b := Fintype.card_fin _
  have hf0 := instanceFraction_nonneg covers
  refine coverMax_le covers hmono h b N r θ t _ _ ht (fun i => ?_) (fun i => ?_)
  · have hlevels := instanceMean_le_levels r L
      (fun O => Real.exp (t * min (instanceFraction covers O) θ) - 1) i
      (fun O => sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht.le (le_min (hf0 O) hθ))))
      (c := Real.exp (t * θ) - 1)
      (fun O => sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)) 1)
      u P T hu (by rwa [hcard]) (by rwa [hcard])
    rw [instanceMean_sub_one] at hlevels
    have hexp := Real.add_one_le_exp (∑ ℓ ∈ Finset.range (L + 1), P ℓ * u ℓ +
      T * (Real.exp (t * θ) - 1))
    linarith
  · have hlevels := instanceMean_le_levels r L
      (fun O => max (instanceFraction covers O - θ) 0) i (fun O => le_max_right _ _) (c := 1)
      (fun O => max_le (by linarith [instanceFraction_le_one covers O]) zero_le_one)
      v P T hv (by rwa [hcard]) (by rwa [hcard])
    simpa using hlevels

end leanSphincs.MultiUser.Cover

end
