module

public import Proof.MultiUser.Infrastructure.Mean
public import Proof.MultiUser.Cover.Occupancy

@[expose] public section

/-!
# A bound on the largest covered fraction among `N` users

The covered fraction of a user is the sum over the instances of the fraction that each covers,
`f`. Cut `f` at a threshold `θ`. The cut parts are bounded and negatively dependent, so the mean
of their largest sum over the users is bounded through `exp`: by `(log N + 2^b w) / t` when the
mean of `exp (t min(f, θ))` at one instance is at most `exp w`. What exceeds `θ` is rare and is
summed over all instances of all users: `N 2^b τ` for `τ` the mean of `max (f - θ) 0`.

Both means are over what the signatures of one user open at one instance, `instanceMean`.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

/-- `average_prod_le_prod_average` for real functions. -/
theorem mean_prod_le_prod_mean [Nonempty I] [Nonempty S] (r : ℕ) (g : I → List S → ℝ)
    (hnonneg : ∀ i L, 0 ≤ g i L) (hmono : ∀ i L L', L ⊆ L' → g i L ≤ g i L') :
    mean (fun digests : Fin r → I × S => ∏ i, g i (openedAt (List.ofFn digests) i)) ≤
      ∏ i, mean (fun digests : Fin r → I × S => g i (openedAt (List.ofFn digests) i)) := by
  have h := average_prod_le_prod_average r (fun i L => ENNReal.ofReal (g i L))
    (fun i L L' hL => ENNReal.ofReal_le_ofReal (hmono i L L' hL))
  have hterm : ∀ i, average (fun digests : Fin r → I × S =>
      ENNReal.ofReal (g i (openedAt (List.ofFn digests) i))) =
      ENNReal.ofReal (mean fun digests : Fin r → I × S => g i (openedAt (List.ofFn digests) i)) :=
    fun i => average_ofReal fun _ => hnonneg i _
  simp only [← ENNReal.ofReal_prod_of_nonneg fun i _ => hnonneg i _, hterm] at h
  rw [average_ofReal fun _ => Finset.prod_nonneg fun i _ => hnonneg i _,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ => mean_nonneg fun _ => hnonneg i _] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.prod_nonneg fun i _ => mean_nonneg fun _ => hnonneg i _)).mp h

/-- The mean of a function of what `r` signatures open at instance `i`. -/
noncomputable def instanceMean (r : ℕ) (φ : List S → ℝ) (i : I) : ℝ :=
  mean fun digests : Fin r → I × S => φ (openedAt (List.ofFn digests) i)

/-- The largest sum over the instances among `N` users, for a function `f` of what an instance
has opened that grows with it. -/
theorem mean_max_sum_le [Nonempty I] [Nonempty S] {N r : ℕ} (f : List S → ℝ)
    (hmono : ∀ L L', L ⊆ L' → f L ≤ f L') (θ t w τ : ℝ) (ht : 0 < t)
    (hbulk : ∀ i : I, instanceMean r (fun L => Real.exp (t * min (f L) θ)) i ≤ Real.exp w)
    (htail : ∀ i : I, instanceMean r (fun L => max (f L - θ) 0) i ≤ τ)
    (Y : (Fin N → Fin r → I × S) → ℝ)
    (hY : ∀ digests, ∃ u, Y digests ≤ ∑ i, f (openedAt (List.ofFn (digests u)) i)) :
    mean Y ≤ (Real.log N + Fintype.card I * w) / t + N * (Fintype.card I * τ) := by
  classical
  have hN : 0 < N := by
    obtain ⟨u, -⟩ := hY fun _ _ => Classical.arbitrary _
    exact Nat.pos_of_ne_zero fun h => (h ▸ u).elim0
  set B : (Fin N → Fin r → I × S) → ℝ := fun digests =>
    ∑ u, ∑ i, max (f (openedAt (List.ofFn (digests u)) i) - θ) 0 with hB
  set Z : Fin N → (Fin N → Fin r → I × S) → ℝ := fun u digests =>
    ∑ i, min (f (openedAt (List.ofFn (digests u)) i)) θ with hZ
  -- The cut parts.
  have hsplit : ∀ digests, ∃ u, Y digests - B digests ≤ Z u digests := by
    intro digests
    obtain ⟨u, hu⟩ := hY digests
    refine ⟨u, ?_⟩
    have hsum : ∑ i, f (openedAt (List.ofFn (digests u)) i) =
        Z u digests + ∑ i, max (f (openedAt (List.ofFn (digests u)) i) - θ) 0 := by
      rw [hZ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total (f (openedAt (List.ofFn (digests u)) i)) θ with hle | hle
      · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hle, max_eq_left (by linarith)]; ring
    have hle : ∑ i, max (f (openedAt (List.ofFn (digests u)) i) - θ) 0 ≤ B digests :=
      Finset.single_le_sum
        (f := fun u => ∑ i, max (f (openedAt (List.ofFn (digests u)) i) - θ) 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ u)
    linarith
  have hexp : ∀ u, mean (fun digests => Real.exp (t * Z u digests)) ≤
      Real.exp (Fintype.card I * w) := by
    intro u
    have hprod : ∀ digests : Fin N → Fin r → I × S, Real.exp (t * Z u digests) =
        ∏ i, Real.exp (t * min (f (openedAt (List.ofFn (digests u)) i)) θ) := by
      intro digests
      rw [hZ, Finset.mul_sum, Real.exp_sum]
    simp only [hprod]
    rw [mean_eval u fun digests : Fin r → I × S =>
      ∏ i, Real.exp (t * min (f (openedAt (List.ofFn digests) i)) θ)]
    refine (mean_prod_le_prod_mean r (fun _ L => Real.exp (t * min (f L) θ))
      (fun _ _ => (Real.exp_pos _).le) (fun _ L L' hL => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (min_le_min_right θ (hmono L L' hL)) ht.le))).trans ?_
    calc ∏ i : I, mean (fun digests : Fin r → I × S =>
            Real.exp (t * min (f (openedAt (List.ofFn digests) i)) θ))
        ≤ ∏ _i : I, Real.exp w :=
          Finset.prod_le_prod₀ (fun _ _ => mean_nonneg fun _ => (Real.exp_pos _).le)
            fun i _ => hbulk i
      _ = Real.exp (Fintype.card I * w) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  have hbulk' : mean (fun digests => Y digests - B digests) ≤
      Real.log (N * Real.exp (Fintype.card I * w)) / t := by
    refine mean_le_log_div _ Z hsplit ht ?_
    calc ∑ u, mean (fun digests => Real.exp (t * Z u digests))
        ≤ ∑ _u : Fin N, Real.exp (Fintype.card I * w) :=
          Finset.sum_le_sum fun u _ => hexp u
      _ = N * Real.exp (Fintype.card I * w) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htail' : mean B ≤ N * (Fintype.card I * τ) := by
    rw [hB, mean_sum]
    calc ∑ u, mean (fun digests : Fin N → Fin r → I × S =>
            ∑ i, max (f (openedAt (List.ofFn (digests u)) i) - θ) 0)
        ≤ ∑ _u : Fin N, (Fintype.card I * τ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [mean_eval u fun digests : Fin r → I × S =>
            ∑ i, max (f (openedAt (List.ofFn digests) i) - θ) 0, mean_sum]
          calc ∑ i, mean (fun digests : Fin r → I × S =>
                  max (f (openedAt (List.ofFn digests) i) - θ) 0)
              ≤ ∑ _i : I, τ := Finset.sum_le_sum fun i _ => htail i
            _ = Fintype.card I * τ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = N * (Fintype.card I * τ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog : Real.log (N * Real.exp (Fintype.card I * w)) = Real.log N + Fintype.card I * w := by
    rw [Real.log_mul (Nat.cast_ne_zero.mpr hN.ne') (Real.exp_pos _).ne', Real.log_exp]
  have hYB : mean Y = mean (fun digests => Y digests - B digests) + mean B := by
    rw [mean_sub]; ring
  rw [hYB, ← hlog]
  exact add_le_add hbulk' htail'

/-! ## The covered fraction as a sum over the instances -/

open Classical in
/-- The fraction of the selections of an instance that the opened ones cover. -/
noncomputable def instanceFraction (covers : List S → S → Prop) (opened : List S) : ℝ :=
  ((Finset.univ.filter fun s => covers opened s).card : ℝ) / Fintype.card S

omit [Fintype I] [DecidableEq I] in
theorem instanceFraction_nonneg (covers : List S → S → Prop) (opened : List S) :
    0 ≤ instanceFraction covers opened :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype I] [DecidableEq I] in
theorem instanceFraction_le_one (covers : List S → S → Prop) (opened : List S) :
    instanceFraction covers opened ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_univ _

omit [Fintype I] [DecidableEq I] in
theorem instanceFraction_mono {covers : List S → S → Prop}
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s) {L L' : List S} (hL : L ⊆ L') :
    instanceFraction covers L ≤ instanceFraction covers L' := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono L L' s hL (Finset.mem_filter.mp hs).2⟩

/-- The covered fraction of a key is the sum of the fractions that its instances cover, over the
`2^h` instances of the tree. -/
theorem coveredFraction_eq_sum (covers : List S → S → Prop) (h b : ℕ)
    (signatures : List (Fin (2 ^ b) × S)) :
    coveredFraction covers h b signatures =
      ENNReal.ofReal ((∑ i, instanceFraction covers (openedAt signatures i)) / 2 ^ h) := by
  classical
  have hcard : (Finset.univ.filter fun digest : Fin (2 ^ b) × S =>
      covers (openedAt signatures digest.1) digest.2).card =
      ∑ i, (Finset.univ.filter fun s => covers (openedAt signatures i) s).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [coveredFraction, instanceFraction]
  · have hS' : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    have hreal : (∑ i, instanceFraction covers (openedAt signatures i)) / 2 ^ h =
        ((∑ i, (Finset.univ.filter fun s => covers (openedAt signatures i) s).card : ℕ) : ℝ) /
          (2 ^ h * Fintype.card S) := by
      simp only [instanceFraction, ← Finset.sum_div, Nat.cast_sum]
      rw [div_div, mul_comm]
    rw [hreal, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
    unfold coveredFraction
    rw [← hcard]

/-- **The largest covered fraction among `N` users**, from two means at one instance: of
`exp (t min(f, θ))` and of `max (f - θ) 0`, for `f` the fraction that the instance covers. -/
theorem coverMax_le [Nonempty S] (covers : List S → S → Prop)
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s) (h b N r : ℕ) (θ t w τ : ℝ)
    (ht : 0 < t)
    (hbulk : ∀ i : Fin (2 ^ b),
      instanceMean r (fun L => Real.exp (t * min (instanceFraction covers L) θ)) i ≤ Real.exp w)
    (htail : ∀ i : Fin (2 ^ b),
      instanceMean r (fun L => max (instanceFraction covers L - θ) 0) i ≤ τ) :
    coverMax covers h b N r ≤
      ENNReal.ofReal (((Real.log N + 2 ^ b * w) / t + N * (2 ^ b * τ)) / 2 ^ h) := by
  classical
  unfold coverMax
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [average]
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hsup : ∀ digests : Fin N → Fin r → Fin (2 ^ b) × S, ∃ u : Fin N,
        (⨆ user, coveredFraction covers h b (List.ofFn (digests user))) =
          coveredFraction covers h b (List.ofFn (digests u)) := fun digests =>
      (exists_eq_ciSup_of_finite
        (f := fun user => coveredFraction covers h b (List.ofFn (digests user)))).imp
        fun _ hu => hu.symm
    choose u hu using hsup
    simp only [hu]
    simp only [coveredFraction_eq_sum]
    rw [average_ofReal fun _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => instanceFraction_nonneg _ _) (by positivity), mean_div_const]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    have hmain := mean_max_sum_le (I := Fin (2 ^ b)) (N := N) (r := r) (instanceFraction covers)
      (fun L L' hL => instanceFraction_mono hmono hL) θ t w τ ht hbulk htail
      (fun digests => ∑ i, instanceFraction covers (openedAt (List.ofFn (digests (u digests))) i))
      (fun digests => ⟨u digests, le_rfl⟩)
    simpa using hmain

end leanSphincs.MultiUser.Cover

end
