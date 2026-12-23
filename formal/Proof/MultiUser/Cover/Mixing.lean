module

public import Proof.MultiUser.Cover.Bound

@[expose] public section

/-!
# What `r` signatures open at one instance

The number of the `r` signatures that fall on one of `M` instances is binomial, and those that
do carry independent uniform selections. So the mean of a function of what is opened there,
`instanceMean`, is the binomial mixture of its means at `ℓ` uniform selections, `selectionMean`.
-/

namespace leanSphincs.MultiUser.Cover

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

/-- The mean of `φ` at `ℓ` uniform selections. -/
noncomputable def selectionMean (ℓ : ℕ) (φ : List S → ℝ) : ℝ :=
  mean fun selections : Fin ℓ → S => φ (List.ofFn selections)

omit [Fintype I] [DecidableEq I] in
theorem selectionMean_zero (φ : List S → ℝ) : selectionMean 0 φ = φ [] := by
  simp [selectionMean, mean_const]

omit [Fintype I] [DecidableEq I] in
theorem selectionMean_succ (ℓ : ℕ) (φ : List S → ℝ) :
    selectionMean (ℓ + 1) φ = mean fun s : S => selectionMean ℓ fun L => φ (s :: L) := by
  simp only [selectionMean]
  rw [mean_fin_succ]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

omit [Fintype I] [DecidableEq I] in
theorem selectionMean_mono {ℓ : ℕ} {φ ψ : List S → ℝ}
    (h : ∀ L : List S, L.length = ℓ → φ L ≤ ψ L) : selectionMean ℓ φ ≤ selectionMean ℓ ψ :=
  mean_mono fun _ => h _ (List.length_ofFn)

/-- The probability that `ℓ` of `r` signatures fall on one of `M` instances. -/
noncomputable def binomialWeight (M r ℓ : ℕ) : ℝ :=
  r.choose ℓ * (M : ℝ)⁻¹ ^ ℓ * (1 - (M : ℝ)⁻¹) ^ (r - ℓ)

theorem binomialWeight_of_lt {M r ℓ : ℕ} (h : r < ℓ) : binomialWeight M r ℓ = 0 := by
  simp [binomialWeight, Nat.choose_eq_zero_of_lt h]

theorem binomialWeight_succ_zero (M r : ℕ) :
    binomialWeight M (r + 1) 0 = (1 - (M : ℝ)⁻¹) * binomialWeight M r 0 := by
  simp [binomialWeight, pow_succ, mul_comm]

theorem binomialWeight_succ_succ (M r ℓ : ℕ) :
    binomialWeight M (r + 1) (ℓ + 1) =
      (M : ℝ)⁻¹ * binomialWeight M r ℓ + (1 - (M : ℝ)⁻¹) * binomialWeight M r (ℓ + 1) := by
  rcases Nat.lt_or_ge r (ℓ + 1) with h | h
  · simp only [binomialWeight, Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt h,
      Nat.add_sub_add_right]
    push_cast
    ring
  · have hsub : r - ℓ = (r - (ℓ + 1)) + 1 := by omega
    simp only [binomialWeight, Nat.choose_succ_succ, Nat.add_sub_add_right]
    rw [hsub]
    push_cast
    ring

theorem binomialWeight_nonneg {M : ℕ} (hM : 0 < M) (r ℓ : ℕ) : 0 ≤ binomialWeight M r ℓ := by
  have h1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  have h0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
    (pow_nonneg (by linarith) _)

/-- The mean over the instance of the first signature. -/
theorem mean_ite_eq [Nonempty I] (i : I) (x y : ℝ) :
    mean (fun j : I => if j = i then x else y) =
      (Fintype.card I : ℝ)⁻¹ * x + (1 - (Fintype.card I : ℝ)⁻¹) * y := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ j : I, (if j = i then x else y) = x + (Fintype.card I - 1) * y := by
    have hterm : ∀ j : I, (if j = i then x else y) = y + if j = i then x - y else 0 :=
      fun j => by split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [mean, hsum]
  field_simp

/-- The first signature falls on instance `i` with probability `1 / M`, and then adds its
selection to what is opened there. -/
theorem instanceMean_succ [Nonempty I] [Nonempty S] (r : ℕ) (φ : List S → ℝ) (i : I) :
    instanceMean (r + 1) φ i =
      (Fintype.card I : ℝ)⁻¹ * mean (fun s : S => instanceMean r (fun L => φ (s :: L)) i) +
        (1 - (Fintype.card I : ℝ)⁻¹) * instanceMean r φ i := by
  have hopen : ∀ (digest : I × S) (rest : Fin r → I × S),
      φ (openedAt (List.ofFn (Fin.cons digest rest : Fin (r + 1) → I × S)) i) =
        if digest.1 = i then φ (digest.2 :: openedAt (List.ofFn rest) i)
        else φ (openedAt (List.ofFn rest) i) := by
    intro digest rest
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, openedAt_cons]
    split_ifs <;> rfl
  simp only [instanceMean]
  rw [mean_fin_succ, mean_prod]
  simp only [hopen]
  have hinner : ∀ j : I, (mean fun s : S => mean fun rest : Fin r → I × S =>
      if j = i then φ (s :: openedAt (List.ofFn rest) i)
      else φ (openedAt (List.ofFn rest) i)) =
      if j = i then mean (fun s : S => mean fun rest : Fin r → I × S =>
        φ (s :: openedAt (List.ofFn rest) i))
      else mean fun rest : Fin r → I × S => φ (openedAt (List.ofFn rest) i) := by
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, mean_const]
  simp only [hinner]
  exact mean_ite_eq i _ _

/-- **The law of what is opened at one instance**: a binomial number of uniform selections. -/
theorem instanceMean_eq_sum [Nonempty I] [Nonempty S] (r : ℕ) (φ : List S → ℝ) (i : I) :
    instanceMean r φ i =
      ∑ ℓ ∈ Finset.range (r + 1), binomialWeight (Fintype.card I) r ℓ * selectionMean ℓ φ := by
  induction r generalizing φ with
  | zero =>
    simp [instanceMean, selectionMean, binomialWeight, mean_const, openedAt]
  | succ r ih =>
    rw [instanceMean_succ]
    simp only [ih]
    rw [mean_sum]
    simp only [mean_const_mul, ← selectionMean_succ]
    rw [Finset.sum_range_succ' (fun ℓ => binomialWeight _ (r + 1) ℓ * selectionMean ℓ φ) (r + 1)]
    simp only [binomialWeight_succ_succ, binomialWeight_succ_zero]
    have hshift : ∑ ℓ ∈ Finset.range (r + 1),
        binomialWeight (Fintype.card I) r ℓ * selectionMean ℓ φ =
        ∑ ℓ ∈ Finset.range (r + 1),
          binomialWeight (Fintype.card I) r (ℓ + 1) * selectionMean (ℓ + 1) φ +
        binomialWeight (Fintype.card I) r 0 * selectionMean 0 φ := by
      rw [← Finset.sum_range_succ'
        (fun ℓ => binomialWeight (Fintype.card I) r ℓ * selectionMean ℓ φ) (r + 1),
        Finset.sum_range_succ _ (r + 1), binomialWeight_of_lt (Nat.lt_succ_self r)]
      ring
    have hsum : ∑ ℓ ∈ Finset.range (r + 1),
        ((Fintype.card I : ℝ)⁻¹ * binomialWeight (Fintype.card I) r ℓ +
          (1 - (Fintype.card I : ℝ)⁻¹) * binomialWeight (Fintype.card I) r (ℓ + 1)) *
          selectionMean (ℓ + 1) φ =
        (Fintype.card I : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (r + 1),
          binomialWeight (Fintype.card I) r ℓ * selectionMean (ℓ + 1) φ +
        (1 - (Fintype.card I : ℝ)⁻¹) * ∑ ℓ ∈ Finset.range (r + 1),
          binomialWeight (Fintype.card I) r (ℓ + 1) * selectionMean (ℓ + 1) φ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hshift, hsum]
    ring

end leanSphincs.MultiUser.Cover

end
