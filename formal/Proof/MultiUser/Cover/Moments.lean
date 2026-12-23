module

public import Proof.MultiUser.Cover.Levels
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Levels with moments

At a level whose covered fraction `f` has known moments `selectionMean ℓ (f ^ j) ≤ m j`, the two
means that `coverMax_le_of_levels` asks for follow from polynomial bounds:

* `max (x - θ) 0 ≤ x^(q+1) q^q / ((q+1)^(q+1) θ^q)`, which is Bernoulli's inequality;
* `exp y - 1 ≤ ∑_{0<j<p} y^j / j! + (y / s)^p (exp s - ∑_{j<p} s^j / j!)` for `0 ≤ y ≤ s`, since
  the remainder of the exponential series over `y^p` grows with `y`.

A power of the covered fraction is the probability that several independent selections are all
covered.
-/

namespace leanSphincs.MultiUser.Cover

/-- The excess over `θ` against a power. -/
theorem excess_le_pow (q : ℕ) {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ) :
    max (x - θ) 0 ≤ x ^ (q + 1) * (q : ℝ) ^ q / (((q : ℝ) + 1) ^ (q + 1) * θ ^ q) := by
  refine max_le ?_ (by positivity)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp
    linarith
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hbern := one_add_mul_le_pow (a := x * q / ((q + 1) * θ) - 1)
      (by linarith [div_nonneg (mul_nonneg hx hq'.le) (by positivity : (0 : ℝ) ≤ (q + 1) * θ)])
      (q + 1)
    have h1 : 1 + ((q + 1 : ℕ) : ℝ) * (x * q / ((q + 1) * θ) - 1) = (x - θ) * (q / θ) := by
      push_cast
      field_simp
      ring
    have h2 : (1 + (x * q / ((q + 1) * θ) - 1)) ^ (q + 1) =
        x ^ (q + 1) * (q : ℝ) ^ q / (((q : ℝ) + 1) ^ (q + 1) * θ ^ q) * (q / θ) := by
      rw [add_sub_cancel, div_pow, mul_pow, mul_pow, pow_succ (q : ℝ) q, pow_succ θ q]
      field_simp
    rw [h1, h2] at hbern
    exact le_of_mul_le_mul_right hbern (by positivity)

/-- The remainder of the exponential series over `y^p` grows with `y`. -/
theorem exp_sub_sum_le (p : ℕ) {y s : ℝ} (hy : 0 ≤ y) (hys : y ≤ s) (hs : 0 < s) :
    Real.exp y - ∑ j ∈ Finset.range p, y ^ j / (j.factorial : ℝ) ≤
      (y / s) ^ p * (Real.exp s - ∑ j ∈ Finset.range p, s ^ j / (j.factorial : ℝ)) := by
  have hsumy : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hsums : HasSum (fun n : ℕ => s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have hy' := (hasSum_nat_add_iff' p).mpr hsumy
  have hs' := ((hasSum_nat_add_iff' p).mpr hsums).mul_left ((y / s) ^ p)
  refine hasSum_le (fun n => ?_) hy' hs'
  have hpow : y ^ (n + p) ≤ (y / s) ^ p * s ^ (n + p) := by
    have h1 : (y / s) ^ p * s ^ (n + p) = y ^ p * s ^ n := by
      rw [div_pow, pow_add]
      field_simp
    rw [h1, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hys n) (pow_nonneg hy p)
  calc y ^ (n + p) / ((n + p).factorial : ℝ)
      ≤ (y / s) ^ p * s ^ (n + p) / ((n + p).factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ = (y / s) ^ p * (s ^ (n + p) / ((n + p).factorial : ℝ)) := by ring

/-- The remainder of the exponential series is not negative. -/
theorem exp_sub_sum_nonneg (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.exp s - ∑ j ∈ Finset.range p, s ^ j / (j.factorial : ℝ) := by
  have hsums : HasSum (fun n : ℕ => s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  exact ((hasSum_nat_add_iff' p).mpr hsums).nonneg fun n => by positivity

/-- `exp (t min(x, θ)) - 1` against the powers of `x` up to `p`. -/
theorem exp_min_sub_one_le (p : ℕ) (hp : 0 < p) {x θ t : ℝ} (hx : 0 ≤ x) (hθ : 0 < θ)
    (ht : 0 < t) :
    Real.exp (t * min x θ) - 1 ≤
      ∑ j ∈ Finset.Ico 1 p, t ^ j * x ^ j / (j.factorial : ℝ) +
        t ^ p * x ^ p * ((Real.exp (t * θ) -
          ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) / (t * θ) ^ p) := by
  have hs : 0 < t * θ := mul_pos ht hθ
  have hy0 : 0 ≤ t * min x θ := mul_nonneg ht.le (le_min hx hθ.le)
  have hys : t * min x θ ≤ t * θ := mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le
  have hyx : t * min x θ ≤ t * x := mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
  have hrem := exp_sub_sum_le p hy0 hys hs
  have hR := exp_sub_sum_nonneg p hs.le
  have hsplit : ∑ j ∈ Finset.range p, (t * min x θ) ^ j / (j.factorial : ℝ) =
      1 + ∑ j ∈ Finset.Ico 1 p, (t * min x θ) ^ j / (j.factorial : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp]
    simp
  have hterms : ∑ j ∈ Finset.Ico 1 p, (t * min x θ) ^ j / (j.factorial : ℝ) ≤
      ∑ j ∈ Finset.Ico 1 p, t ^ j * x ^ j / (j.factorial : ℝ) := by
    refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ hy0 hyx j
  have hlast : (t * min x θ / (t * θ)) ^ p * (Real.exp (t * θ) -
        ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) ≤
      t ^ p * x ^ p * ((Real.exp (t * θ) -
          ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) / (t * θ) ^ p) := by
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hyx p)
      (div_nonneg hR (pow_nonneg hs.le p))
  rw [hsplit] at hrem
  linarith

/-! ## The means of a level from its moments -/

variable {S : Type} [Fintype S]

open Classical in
/-- The fraction that an instance covers is the mean of the indicator of being covered. -/
theorem instanceFraction_eq_mean (covers : List S → S → Prop) (opened : List S) :
    instanceFraction covers opened = mean fun s => if covers opened s then (1 : ℝ) else 0 := by
  simp [instanceFraction, mean, Finset.sum_boole]

open Classical in
/-- A power of the covered fraction is the probability that independent selections are all
covered. -/
theorem instanceFraction_pow (covers : List S → S → Prop) (opened : List S) (p : ℕ) :
    instanceFraction covers opened ^ p =
      mean fun targets : Fin p → S =>
        if ∀ q, covers opened (targets q) then (1 : ℝ) else 0 := by
  have hprod : ∀ targets : Fin p → S,
      (if ∀ q, covers opened (targets q) then (1 : ℝ) else 0) =
        ∏ q, (if covers opened (targets q) then (1 : ℝ) else 0) := by
    intro targets
    rw [Finset.prod_boole]
    simp
  simp only [hprod]
  rw [mean_prod_pi (fun _ s => if covers opened s then (1 : ℝ) else 0), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, instanceFraction_eq_mean]

/-- The mean excess of a level from one of its moments. -/
theorem selectionMean_excess_le_moment [Nonempty S] (ℓ q : ℕ) (f : List S → ℝ)
    (hf : ∀ O, 0 ≤ f O) {θ m : ℝ} (hθ : 0 < θ)
    (hm : selectionMean ℓ (fun O => f O ^ (q + 1)) ≤ m) :
    selectionMean ℓ (fun O => max (f O - θ) 0) ≤
      m * ((q : ℝ) ^ q / (((q : ℝ) + 1) ^ (q + 1) * θ ^ q)) := by
  calc selectionMean ℓ (fun O => max (f O - θ) 0)
      ≤ selectionMean ℓ (fun O => f O ^ (q + 1) *
          ((q : ℝ) ^ q / (((q : ℝ) + 1) ^ (q + 1) * θ ^ q))) :=
        selectionMean_mono fun O _ => by
          rw [← mul_div_assoc]
          exact excess_le_pow q (hf O) hθ
    _ = selectionMean ℓ (fun O => f O ^ (q + 1)) *
          ((q : ℝ) ^ q / (((q : ℝ) + 1) ^ (q + 1) * θ ^ q)) := by
        simp only [selectionMean, mean_mul_const]
    _ ≤ m * ((q : ℝ) ^ q / (((q : ℝ) + 1) ^ (q + 1) * θ ^ q)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)

/-- The mean of `exp (t min(f, θ)) - 1` at a level from its moments up to `p`. -/
theorem selectionMean_exp_sub_one_le_moments [Nonempty S] (ℓ p : ℕ) (hp : 0 < p)
    (f : List S → ℝ) (hf : ∀ O, 0 ≤ f O) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (m : ℕ → ℝ)
    (hm : ∀ j, 1 ≤ j → j ≤ p → selectionMean ℓ (fun O => f O ^ j) ≤ m j) :
    selectionMean ℓ (fun O => Real.exp (t * min (f O) θ) - 1) ≤
      ∑ j ∈ Finset.Ico 1 p, t ^ j * m j / (j.factorial : ℝ) +
        t ^ p * m p * ((Real.exp (t * θ) -
          ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) / (t * θ) ^ p) := by
  have hR : 0 ≤ (Real.exp (t * θ) - ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) /
      (t * θ) ^ p :=
    div_nonneg (exp_sub_sum_nonneg p (mul_pos ht hθ).le) (pow_nonneg (mul_pos ht hθ).le p)
  calc selectionMean ℓ (fun O => Real.exp (t * min (f O) θ) - 1)
      ≤ selectionMean ℓ (fun O => ∑ j ∈ Finset.Ico 1 p, t ^ j * f O ^ j / (j.factorial : ℝ) +
          t ^ p * f O ^ p * ((Real.exp (t * θ) -
            ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) / (t * θ) ^ p)) :=
        selectionMean_mono fun O _ => exp_min_sub_one_le p hp (hf O) hθ ht
    _ = ∑ j ∈ Finset.Ico 1 p, t ^ j * selectionMean ℓ (fun O => f O ^ j) / (j.factorial : ℝ) +
          t ^ p * selectionMean ℓ (fun O => f O ^ p) * ((Real.exp (t * θ) -
            ∑ j ∈ Finset.range p, (t * θ) ^ j / (j.factorial : ℝ)) / (t * θ) ^ p) := by
        simp only [selectionMean, mean_add, mean_sum, mean_mul_const, mean_const_mul,
          mean_div_const]
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
        · have hj' := Finset.mem_Ico.mp hj
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hm j hj'.1 hj'.2.le) (pow_nonneg ht.le j))
            (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hm p hp le_rfl) (pow_nonneg ht.le p)) hR

end leanSphincs.MultiUser.Cover

end
