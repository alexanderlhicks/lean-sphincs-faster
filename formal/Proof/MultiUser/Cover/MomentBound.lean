module

public import Proof.MultiUser.Cover.Moments
public import Proof.MultiUser.Cover.Weights

@[expose] public section

/-!
# The largest covered fraction among `N` users from the moments of the levels

`momentBound` evaluates `coverMax_le_of_levels` in rational arithmetic for any few-time scheme,
from a table `m ℓ j` that bounds the `j`-th moment of the fraction that `ℓ` signatures cover.
The threshold `θ` is free, and `t θ = σ / 64`. `Cover/Certificate.lean` evaluates it at tables
of rounded moments.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

/-- The bound of order `p` on the mean of `exp (t min(f, θ)) - 1` at a level with moments `m`. -/
def bulkTerm (m : ℕ → ℚ) (θ : ℚ) (σ p : ℕ) : ℚ :=
  ∑ j ∈ Finset.Ico 1 p, ((σ : ℚ) / 64 / θ) ^ j * m j / j.factorial +
    ((σ : ℚ) / 64 / θ) ^ p * m p *
      ((expHi ^ σ - ∑ j ∈ Finset.range p, ((σ : ℚ) / 64) ^ j / j.factorial) /
        ((σ : ℚ) / 64) ^ p)

/-- The best of the orders up to `pb` and of the trivial bound `exp (t θ) - 1`. -/
def bulkMoment (m : ℕ → ℚ) (θ : ℚ) (σ pb : ℕ) : ℚ :=
  (List.range pb).foldl (fun best i => min best (bulkTerm m θ σ (i + 1))) (expHi ^ σ - 1)

/-- The bound from the moment `q + 1` on the mean of `max (f - θ) 0`. -/
def excessTerm (m : ℕ → ℚ) (θ : ℚ) (q : ℕ) : ℚ :=
  m (q + 1) * ((q : ℚ) ^ q / (((q : ℚ) + 1) ^ (q + 1) * θ ^ q))

/-- The best of the moments up to `pt` and of the trivial bound `1`. -/
def excessMoment (m : ℕ → ℚ) (θ : ℚ) (pt : ℕ) : ℚ :=
  (List.range pt).foldl (fun best q => min best (excessTerm m θ q)) 1

/-- **The bound on the largest covered fraction among `2^ν` users** of a few-time scheme whose
levels have the moments `m`, on a key of height `h` that keeps `2^b` instances and signs `r`
times. The threshold `θ`, the slope `σ`, the orders `pb` and `pt` and the last level `L` that
is evaluated are free. -/
def momentBound (m : ℕ → ℕ → ℚ) (h b ν r : ℕ) (θ : ℚ) (σ pb pt L : ℕ) : ℚ :=
  ((ν * log2Hi + 2 ^ b * (∑ ℓ ∈ Finset.range (L + 1), weight b r ℓ * bulkMoment (m ℓ) θ σ pb +
        tailWeight b r L * (expHi ^ σ - 1))) * (64 * θ / σ) +
    2 ^ ν * (2 ^ b * (∑ ℓ ∈ Finset.range (L + 1), weight b r ℓ * excessMoment (m ℓ) θ pt +
        tailWeight b r L))) / 2 ^ h

theorem le_cast_foldl_min (x : ℝ) (g : ℕ → ℚ) (l : List ℕ) (init : ℚ) (hinit : x ≤ (init : ℝ))
    (hg : ∀ i ∈ l, x ≤ (g i : ℝ)) :
    x ≤ ((l.foldl (fun best i => min best (g i)) init : ℚ) : ℝ) := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons a l ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ fun i hi => hg i (List.mem_cons_of_mem _ hi)
    rw [Rat.cast_min]
    exact le_min hinit (hg a List.mem_cons_self)

variable {S : Type} [Fintype S]

theorem selectionMean_le_bulkMoment [Nonempty S] (ℓ : ℕ) (f : List S → ℝ) (hf : ∀ O, 0 ≤ f O)
    (m : ℕ → ℚ) (θ : ℚ) (σ pb : ℕ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hm : ∀ j, 1 ≤ j → j ≤ pb → selectionMean ℓ (fun O => f O ^ j) ≤ (m j : ℝ)) :
    selectionMean ℓ (fun O => Real.exp ((σ : ℝ) / 64 / (θ : ℝ) * min (f O) (θ : ℝ)) - 1) ≤
      ((bulkMoment m θ σ pb : ℚ) : ℝ) := by
  have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hσ' : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have ht : (0 : ℝ) < (σ : ℝ) / 64 / (θ : ℝ) := by positivity
  have htθ : (σ : ℝ) / 64 / (θ : ℝ) * (θ : ℝ) = (σ : ℝ) / 64 := by field_simp
  have hexp : Real.exp ((σ : ℝ) / 64) ≤ (expHi : ℝ) ^ σ := exp_le_expHi_pow σ
  unfold bulkMoment
  refine le_cast_foldl_min _ _ _ _ ?_ fun i hi => ?_
  · push_cast
    refine mean_le_of_le fun O => ?_
    have h1 : Real.exp ((σ : ℝ) / 64 / (θ : ℝ) * min (f (List.ofFn O)) (θ : ℝ)) ≤
        Real.exp ((σ : ℝ) / 64 / (θ : ℝ) * (θ : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)
    rw [htθ] at h1
    linarith
  · have hi' : i + 1 ≤ pb := Nat.succ_le_of_lt (List.mem_range.mp hi)
    have hmom := selectionMean_exp_sub_one_le_moments ℓ (i + 1) (Nat.succ_pos i) f hf hθ' ht
      (fun j => (m j : ℝ)) fun j h1 h2 => hm j h1 (h2.trans hi')
    refine hmom.trans ?_
    have hmp : (0 : ℝ) ≤ (m (i + 1) : ℝ) :=
      (mean_nonneg fun _ => pow_nonneg (hf _) _).trans (hm (i + 1) (Nat.succ_pos i).nat_succ_le hi')
    have hcast : ((bulkTerm m θ σ (i + 1) : ℚ) : ℝ) =
        ∑ j ∈ Finset.Ico 1 (i + 1), ((σ : ℝ) / 64 / (θ : ℝ)) ^ j * (m j : ℝ) / (j.factorial : ℝ) +
          ((σ : ℝ) / 64 / (θ : ℝ)) ^ (i + 1) * (m (i + 1) : ℝ) *
            (((expHi : ℝ) ^ σ - ∑ j ∈ Finset.range (i + 1), ((σ : ℝ) / 64) ^ j /
              (j.factorial : ℝ)) / ((σ : ℝ) / 64) ^ (i + 1)) := by
      unfold bulkTerm
      push_cast
      rfl
    rw [hcast, htθ]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem selectionMean_le_excessMoment [Nonempty S] (ℓ : ℕ) (f : List S → ℝ) (hf : ∀ O, 0 ≤ f O)
    (hf1 : ∀ O, f O ≤ 1) (m : ℕ → ℚ) (θ : ℚ) (pt : ℕ) (hθ : 0 < θ)
    (hm : ∀ j, 1 ≤ j → j ≤ pt → selectionMean ℓ (fun O => f O ^ j) ≤ (m j : ℝ)) :
    selectionMean ℓ (fun O => max (f O - (θ : ℝ)) 0) ≤ ((excessMoment m θ pt : ℚ) : ℝ) := by
  have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  unfold excessMoment
  refine le_cast_foldl_min _ _ _ _ ?_ fun q hq => ?_
  · push_cast
    exact mean_le_of_le fun O => max_le (by linarith [hf1 (List.ofFn O)]) zero_le_one
  · have hq' : q + 1 ≤ pt := Nat.succ_le_of_lt (List.mem_range.mp hq)
    have hmom := selectionMean_excess_le_moment ℓ q f hf hθ'
      (hm (q + 1) (Nat.succ_pos q).nat_succ_le hq')
    refine hmom.trans (le_of_eq ?_)
    unfold excessTerm
    push_cast
    rfl

/-- **`momentBound` bounds the largest covered fraction among `2^ν` users.** -/
theorem coverMax_le_momentBound [Nonempty S] (covers : List S → S → Prop)
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s) (m : ℕ → ℕ → ℚ) (h b ν r : ℕ) (θ : ℚ)
    (σ pb pt L : ℕ) (hθ : 0 < θ) (hσ : 0 < σ) (hx : r < (L + 2) * 2 ^ b)
    (hm : ∀ ℓ ≤ L, ∀ j, 1 ≤ j → j ≤ max pb pt →
      selectionMean ℓ (fun O => instanceFraction covers O ^ j) ≤ (m ℓ j : ℝ)) :
    coverMax covers h b (2 ^ ν) r ≤
      ENNReal.ofReal ((momentBound m h b ν r θ σ pb pt L : ℚ) : ℝ) := by
  have hθ' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hσ' : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have ht : (0 : ℝ) < (σ : ℝ) / 64 / (θ : ℝ) := by positivity
  have hmain := coverMax_le_of_levels covers hmono h b (2 ^ ν) r L (θ : ℝ)
    ((σ : ℝ) / 64 / (θ : ℝ)) hθ'.le ht
    (fun ℓ => ((bulkMoment (m ℓ) θ σ pb : ℚ) : ℝ)) (fun ℓ => ((excessMoment (m ℓ) θ pt : ℚ) : ℝ))
    (fun ℓ => ((weight b r ℓ : ℚ) : ℝ)) ((tailWeight b r L : ℚ) : ℝ)
    (fun ℓ hℓ => selectionMean_le_bulkMoment ℓ _ (instanceFraction_nonneg covers) (m ℓ) θ σ pb
      hθ hσ fun j h1 h2 => hm ℓ hℓ j h1 (h2.trans (le_max_left _ _)))
    (fun ℓ hℓ => selectionMean_le_excessMoment ℓ _ (instanceFraction_nonneg covers)
      (instanceFraction_le_one covers) (m ℓ) θ pt hθ
      fun j h1 h2 => hm ℓ hℓ j h1 (h2.trans (le_max_right _ _)))
    (fun ℓ _ => binomialWeight_le_weight b r ℓ) (sum_binomialWeight_le_tailWeight b r L hx)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hT : (0 : ℝ) ≤ ((tailWeight b r L : ℚ) : ℝ) := by
    exact_mod_cast tailWeight_nonneg b r L hx
  have hlog : Real.log ((2 ^ ν : ℕ) : ℝ) ≤ ν * (log2Hi : ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left log_two_le_log2Hi (Nat.cast_nonneg _)
  have hexp : Real.exp ((σ : ℝ) / 64 / (θ : ℝ) * (θ : ℝ)) ≤ (expHi : ℝ) ^ σ := by
    have harg : (σ : ℝ) / 64 / (θ : ℝ) * (θ : ℝ) = (σ : ℝ) / 64 := by field_simp
    rw [harg]
    exact exp_le_expHi_pow σ
  have hcast : ((momentBound m h b ν r θ σ pb pt L : ℚ) : ℝ) =
      ((ν * (log2Hi : ℝ) + 2 ^ b * (∑ ℓ ∈ Finset.range (L + 1),
          ((weight b r ℓ : ℚ) : ℝ) * ((bulkMoment (m ℓ) θ σ pb : ℚ) : ℝ) +
          ((tailWeight b r L : ℚ) : ℝ) * ((expHi : ℝ) ^ σ - 1))) * (64 * (θ : ℝ) / σ) +
        2 ^ ν * (2 ^ b * (∑ ℓ ∈ Finset.range (L + 1),
          ((weight b r ℓ : ℚ) : ℝ) * ((excessMoment (m ℓ) θ pt : ℚ) : ℝ) +
          ((tailWeight b r L : ℚ) : ℝ)))) / 2 ^ h := by
    unfold momentBound
    push_cast
    rfl
  rw [hcast]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
  · have hinv : ∀ x : ℝ, x / ((σ : ℝ) / 64 / (θ : ℝ)) = x * (64 * (θ : ℝ) / σ) := by
      intro x
      field_simp
    rw [hinv]
    refine mul_le_mul_of_nonneg_right (add_le_add hlog ?_) (by positivity)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hT
  · push_cast
    exact le_rfl

end leanSphincs.MultiUser.Cover

end
