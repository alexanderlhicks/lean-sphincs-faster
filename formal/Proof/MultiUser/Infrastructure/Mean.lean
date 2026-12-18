module

public import Proof.MultiUser.Infrastructure.Average
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Means of real functions

`average` takes values in `ℝ≥0∞`. Bounds that use `exp` and `log` are proved for `mean`, its real
twin, and carried over by `average_ofReal`. The bound they are needed for is the soft maximum: the
mean of a maximum is at most `log (∑ mean exp) / t`.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

variable {α β : Type} [Fintype α] [Fintype β]

/-- The mean of `f` at a uniform argument. -/
noncomputable def mean (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

theorem mean_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem mean_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem mean_add (f g : α → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_sub (f g : α → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  simp only [mean]
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_const_mul (c : ℝ) (f : α → ℝ) : mean (fun x => c * f x) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_mul_const (f : α → ℝ) (c : ℝ) : mean (fun x => f x * c) = mean f * c := by
  simp only [mul_comm _ c, mean_const_mul]

theorem mean_div_const (f : α → ℝ) (c : ℝ) : mean (fun x => f x / c) = mean f / c := by
  simp only [div_eq_mul_inv, mean_mul_const]

theorem mean_const [Nonempty α] (c : ℝ) : mean (fun _ : α => c) = c := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hcard

theorem mean_le_of_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : mean f ≤ c :=
  (mean_mono h).trans_eq (mean_const c)

theorem mean_equiv (e : α ≃ β) (f : β → ℝ) : mean (fun x => f (e x)) = mean f := by
  simp only [mean, Fintype.card_congr e]
  rw [Fintype.sum_equiv e (fun x => f (e x)) f fun _ => rfl]

/-- The mean over a product is the mean of the means. -/
theorem mean_prod (f : α × β → ℝ) : mean f = mean fun x => mean fun y => f (x, y) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm]

/-- The mean over `r + 1` values: over the first, then over the others. -/
theorem mean_fin_succ {r : ℕ} (f : (Fin (r + 1) → α) → ℝ) :
    mean f = mean fun x => mean fun rest : Fin r → α => f (Fin.cons x rest) := by
  rw [← mean_equiv (Fin.consEquiv fun _ : Fin (r + 1) => α) f, mean_prod]
  rfl

/-- A function of one of several independent uniform values has the mean it has alone. -/
theorem mean_eval {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι) (g : β → ℝ) :
    mean (fun x : ι → β => g (x u)) = mean g := by
  rw [← mean_equiv (Equiv.funSplitAt u β).symm (fun x : ι → β => g (x u)), mean_prod]
  have hinner : ∀ b : β, (mean fun rest : { j // j ≠ u } → β =>
      g ((Equiv.funSplitAt u β).symm (b, rest) u)) = g b := by
    intro b
    have : Nonempty β := ⟨b⟩
    simp [Equiv.funSplitAt_symm_apply, mean_const]
  simp only [hinner]

theorem mean_comm (f : α → β → ℝ) :
    (mean fun x => mean fun y => f x y) = mean fun y => mean fun x => f x y := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div, div_div, mul_comm]

/-- Independent coordinates: the mean of a product is the product of the means. -/
theorem mean_prod_pi {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → β → ℝ) :
    mean (fun x : ι → β => ∏ i, g i (x i)) = ∏ i, mean (g i) := by
  simp only [mean, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- `average` of a real function is `mean`. -/
theorem average_ofReal {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    average (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (mean f) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [average, mean]
  · have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    simp only [average, mean]
    rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_sum_of_nonneg fun x _ => h x,
      ENNReal.ofReal_natCast]

/-- Jensen's inequality for `exp`. -/
theorem exp_mean_le [Nonempty α] (f : α → ℝ) :
    Real.exp (mean f) ≤ mean fun x => Real.exp (f x) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := f) (fun _ _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, hcard]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  simpa [mean, div_eq_inv_mul] using h

/-- The soft maximum: if `Y` is everywhere below one of the `Z u`, then its mean is at most
`log C / t`, for `C` above the sum of the means of `exp (t * Z u)`. -/
theorem mean_le_log_div [Nonempty α] {ι : Type} [Fintype ι] (Y : α → ℝ) (Z : ι → α → ℝ)
    (hYZ : ∀ x, ∃ u, Y x ≤ Z u x) {t C : ℝ} (ht : 0 < t)
    (hC : ∑ u, mean (fun x => Real.exp (t * Z u x)) ≤ C) :
    mean Y ≤ Real.log C / t := by
  have h1 : Real.exp (t * mean Y) ≤ C := by
    refine le_trans ?_ hC
    rw [← mean_const_mul, ← mean_sum]
    refine (exp_mean_le _).trans (mean_mono fun x => ?_)
    obtain ⟨u, hu⟩ := hYZ x
    calc Real.exp (t * Y x) ≤ Real.exp (t * Z u x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu ht.le)
      _ ≤ ∑ u, Real.exp (t * Z u x) :=
          Finset.single_le_sum (f := fun u => Real.exp (t * Z u x))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u)
  rw [le_div_iff₀ ht, mul_comm]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1

end leanSphincs.MultiUser.Cover

end
