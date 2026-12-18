module

public import Proof.MultiUser.Cover.Mixing
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

/-!
# Rational bounds for the level probabilities

The probability of level `ℓ` is at most `x^ℓ / ℓ! · exp (-(r - ℓ) / M)` for `x = r / M`, and the
levels above `L` have at most `x^(L+1) / (L+1)! · (L + 2) / (L + 2 - x)` together. `exp` is
bounded on the multiples of `1 / 64` by powers of two rationals.
-/

namespace leanSphincs.MultiUser.Cover

/-- A lower bound for `exp (1 / 64)`. -/
def expLo : ℚ := 8321 / 8192

/-- An upper bound for `exp (1 / 64)`. -/
def expHi : ℚ := 4063 / 4000

/-- An upper bound for `log 2`. -/
def log2Hi : ℚ := 6931471808 / 10000000000

theorem expLo_le : (expLo : ℝ) ≤ Real.exp (1 / 64) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / 64) (by norm_num)
  have hval : (expLo : ℝ) = 1 + 1 / 64 + (1 / 64) ^ 2 / 2 := by norm_num [expLo]
  rw [hval]
  exact h

theorem exp_le_expHi : Real.exp (1 / 64) ≤ (expHi : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 64) (by norm_num) (by norm_num [expHi]) ?_
  rw [← Real.exp_nat_mul]
  have h1 : Real.exp ((64 : ℕ) * (1 / 64)) = Real.exp 1 := by norm_num
  rw [h1]
  refine Real.exp_one_lt_d9.le.trans ?_
  norm_num [expHi]

theorem expLo_pos : (0 : ℝ) < (expLo : ℝ) := by norm_num [expLo]

theorem exp_div_eq_pow (m : ℕ) : Real.exp ((m : ℝ) / 64) = Real.exp (1 / 64) ^ m := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem expLo_pow_le (m : ℕ) : (expLo : ℝ) ^ m ≤ Real.exp ((m : ℝ) / 64) := by
  rw [exp_div_eq_pow]
  exact pow_le_pow_left₀ expLo_pos.le expLo_le m

theorem exp_le_expHi_pow (m : ℕ) : Real.exp ((m : ℝ) / 64) ≤ (expHi : ℝ) ^ m := by
  rw [exp_div_eq_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_le_expHi m

theorem log_two_le_log2Hi : Real.log 2 ≤ (log2Hi : ℝ) := by
  refine Real.log_two_lt_d9.le.trans ?_
  norm_num [log2Hi]

theorem exp_neg_le_inv_expLo_pow {y : ℝ} {g : ℕ} (hg : (g : ℝ) / 64 ≤ y) :
    Real.exp (-y) ≤ ((expLo : ℝ) ^ g)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (pow_pos expLo_pos _) ((expLo_pow_le g).trans (Real.exp_le_exp.mpr hg))

/-- The probability of a level against the Poisson term. -/
theorem binomialWeight_le {M : ℕ} (hM : 0 < M) (r ℓ : ℕ) :
    binomialWeight M r ℓ ≤
      ((r : ℝ) / M) ^ ℓ / ℓ.factorial * Real.exp (-(((r - ℓ : ℕ) : ℝ) / M)) := by
  have hinv1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  have hinv0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have hchoose : (r.choose ℓ : ℝ) * (M : ℝ)⁻¹ ^ ℓ ≤ ((r : ℝ) / M) ^ ℓ / ℓ.factorial := by
    have h := Nat.choose_le_pow_div (α := ℝ) ℓ r
    calc (r.choose ℓ : ℝ) * (M : ℝ)⁻¹ ^ ℓ
        ≤ (r : ℝ) ^ ℓ / ℓ.factorial * (M : ℝ)⁻¹ ^ ℓ :=
          mul_le_mul_of_nonneg_right h (pow_nonneg hinv0 _)
      _ = ((r : ℝ) / M) ^ ℓ / ℓ.factorial := by
          rw [div_pow, inv_pow]
          ring
  have hpow : (1 - (M : ℝ)⁻¹) ^ (r - ℓ) ≤ Real.exp (-(((r - ℓ : ℕ) : ℝ) / M)) := by
    have hone : 1 - (M : ℝ)⁻¹ ≤ Real.exp (-(M : ℝ)⁻¹) := by
      have := Real.add_one_le_exp (-(M : ℝ)⁻¹)
      linarith
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - (M : ℝ)⁻¹) hone (r - ℓ)
    rw [← Real.exp_nat_mul] at h
    have harg : ((r - ℓ : ℕ) : ℝ) * -(M : ℝ)⁻¹ = -(((r - ℓ : ℕ) : ℝ) / M) := by ring
    rwa [harg] at h
  unfold binomialWeight
  exact mul_le_mul hchoose hpow (pow_nonneg (by linarith) _) (by positivity)

/-- A bound on the probability that `ℓ` of `r` signatures fall on one of `2^b` instances:
`C(r, ℓ) 2^(-bℓ)` times a bound on `exp (-(r - ℓ) / 2^b)`. -/
def weight (b r ℓ : ℕ) : ℚ :=
  (r.descFactorial ℓ : ℚ) / (ℓ.factorial * (2 ^ b) ^ ℓ) / expLo ^ (64 * (r - ℓ) / 2 ^ b)

theorem binomialWeight_le_weight (b r ℓ : ℕ) :
    binomialWeight (2 ^ b) r ℓ ≤ (weight b r ℓ : ℝ) := by
  have hinv0 : (0 : ℝ) ≤ (((2 ^ b : ℕ) : ℝ))⁻¹ := by positivity
  have hinv1 : (((2 ^ b : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
  have hchoose : (r.choose ℓ : ℝ) = (r.descFactorial ℓ : ℝ) / ℓ.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have hpow : (1 - (((2 ^ b : ℕ) : ℝ))⁻¹) ^ (r - ℓ) ≤
      ((expLo : ℝ) ^ (64 * (r - ℓ) / 2 ^ b))⁻¹ := by
    have hone : 1 - (((2 ^ b : ℕ) : ℝ))⁻¹ ≤ Real.exp (-(((2 ^ b : ℕ) : ℝ))⁻¹) := by
      have := Real.add_one_le_exp (-(((2 ^ b : ℕ) : ℝ))⁻¹)
      linarith
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - (((2 ^ b : ℕ) : ℝ))⁻¹) hone (r - ℓ)
    rw [← Real.exp_nat_mul] at h
    have harg : ((r - ℓ : ℕ) : ℝ) * -(((2 ^ b : ℕ) : ℝ))⁻¹ =
        -(((r - ℓ : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ)) := by ring
    rw [harg] at h
    refine h.trans (exp_neg_le_inv_expLo_pow ?_)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : 64 * (r - ℓ) / 2 ^ b * 2 ^ b ≤ 64 * (r - ℓ) := Nat.div_mul_le_self _ _
    have h2 : ((64 * (r - ℓ) / 2 ^ b * 2 ^ b : ℕ) : ℝ) ≤ ((64 * (r - ℓ) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    push_cast at h2 ⊢
    linarith
  have hcast : (weight b r ℓ : ℝ) =
      (r.descFactorial ℓ : ℝ) / ℓ.factorial * (((2 ^ b : ℕ) : ℝ))⁻¹ ^ ℓ *
        ((expLo : ℝ) ^ (64 * (r - ℓ) / 2 ^ b))⁻¹ := by
    unfold weight
    push_cast
    ring
  rw [hcast]
  unfold binomialWeight
  rw [hchoose]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem weight_nonneg (b r ℓ : ℕ) : 0 ≤ weight b r ℓ := by
  unfold weight expLo
  positivity

/-- A bound on the probability that more than `L` of `r` signatures fall on one of `2^b`
instances. -/
def tailWeight (b r L : ℕ) : ℚ :=
  ((r : ℚ) / 2 ^ b) ^ (L + 1) / (L + 1).factorial * ((L + 2) / (L + 2 - (r : ℚ) / 2 ^ b))

/-- The exponential series beyond `L`, against a geometric series. -/
theorem sum_pow_div_factorial_le (x : ℝ) (hx0 : 0 ≤ x) (L J : ℕ) (hxL : x < L + 2) :
    ∑ j ∈ Finset.range J, x ^ (L + 1 + j) / (L + 1 + j).factorial ≤
      x ^ (L + 1) / (L + 1).factorial * ((L + 2) / (L + 2 - x)) := by
  have hρ0 : 0 ≤ x / (L + 2) := by positivity
  have hρ1 : x / (L + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    exact hxL
  have hgeom : ∀ j : ℕ, x ^ (L + 1 + j) / (L + 1 + j).factorial ≤
      x ^ (L + 1) / (L + 1).factorial * (x / (L + 2)) ^ j := by
    intro j
    have hfact : ((L + 1).factorial : ℝ) * ((L : ℝ) + 2) ^ j ≤ (L + 1 + j).factorial := by
      have h := Nat.factorial_mul_pow_le_factorial (m := L + 1) (n := j)
      have h' : (((L + 1).factorial * (L + 1 + 1) ^ j : ℕ) : ℝ) ≤ ((L + 1 + j).factorial : ℝ) :=
        Nat.cast_le.mpr h
      push_cast at h'
      have h2 : (L : ℝ) + 1 + 1 = L + 2 := by ring
      rwa [h2] at h'
    have hpos : (0 : ℝ) < ((L + 1).factorial : ℝ) * ((L : ℝ) + 2) ^ j := by positivity
    calc x ^ (L + 1 + j) / (L + 1 + j).factorial
        ≤ x ^ (L + 1 + j) / (((L + 1).factorial : ℝ) * ((L : ℝ) + 2) ^ j) :=
          div_le_div_of_nonneg_left (by positivity) hpos hfact
      _ = x ^ (L + 1) / (L + 1).factorial * (x / (L + 2)) ^ j := by
          rw [div_pow, pow_add]
          field_simp
  have hsum : ∑ j ∈ Finset.range J, (x / (L + 2)) ^ j ≤ (L + 2) / (L + 2 - x) := by
    have h1 : (∑ j ∈ Finset.range J, (x / (L + 2)) ^ j) * (1 - x / (L + 2)) ≤ 1 := by
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg hρ0 J]
    have h2 : (L + 2 : ℝ) / (L + 2 - x) = 1 / (1 - x / (L + 2)) := by
      have h3 : (L : ℝ) + 2 - x ≠ 0 := by linarith
      have h4 : (L : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    rw [h2, le_div_iff₀ (by linarith)]
    exact h1
  calc ∑ j ∈ Finset.range J, x ^ (L + 1 + j) / (L + 1 + j).factorial
      ≤ ∑ j ∈ Finset.range J, x ^ (L + 1) / (L + 1).factorial * (x / (L + 2)) ^ j :=
        Finset.sum_le_sum fun j _ => hgeom j
    _ = x ^ (L + 1) / (L + 1).factorial * ∑ j ∈ Finset.range J, (x / (L + 2)) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ x ^ (L + 1) / (L + 1).factorial * ((L + 2) / (L + 2 - x)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

theorem sum_binomialWeight_le_tailWeight (b r L : ℕ) (hx : r < (L + 2) * 2 ^ b) :
    ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), binomialWeight (2 ^ b) r ℓ ≤ (tailWeight b r L : ℝ) := by
  have hM : 0 < 2 ^ b := by positivity
  have hcastM : ((2 ^ b : ℕ) : ℝ) = 2 ^ b := by push_cast; rfl
  have hx0 : (0 : ℝ) ≤ (r : ℝ) / 2 ^ b := by positivity
  have hxL : (r : ℝ) / 2 ^ b < L + 2 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hx
  have hterm : ∀ ℓ, binomialWeight (2 ^ b) r ℓ ≤ ((r : ℝ) / 2 ^ b) ^ ℓ / ℓ.factorial := by
    intro ℓ
    have h := binomialWeight_le hM r ℓ
    rw [hcastM] at h
    refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hcast : (tailWeight b r L : ℝ) = ((r : ℝ) / 2 ^ b) ^ (L + 1) / (L + 1).factorial *
      ((L + 2) / (L + 2 - (r : ℝ) / 2 ^ b)) := by
    unfold tailWeight
    push_cast
    rfl
  rw [hcast]
  calc ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), binomialWeight (2 ^ b) r ℓ
      ≤ ∑ ℓ ∈ Finset.Ico (L + 1) (r + 1), ((r : ℝ) / 2 ^ b) ^ ℓ / ℓ.factorial :=
        Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = ∑ j ∈ Finset.range (r + 1 - (L + 1)),
          ((r : ℝ) / 2 ^ b) ^ (L + 1 + j) / (L + 1 + j).factorial := by
        rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ _ := sum_pow_div_factorial_le _ hx0 L _ hxL

theorem tailWeight_nonneg (b r L : ℕ) (hx : r < (L + 2) * 2 ^ b) : 0 ≤ tailWeight b r L := by
  have hxL : (r : ℚ) / 2 ^ b < L + 2 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hx
  unfold tailWeight
  have : (0 : ℚ) < L + 2 - (r : ℚ) / 2 ^ b := by linarith
  positivity

end leanSphincs.MultiUser.Cover

end
