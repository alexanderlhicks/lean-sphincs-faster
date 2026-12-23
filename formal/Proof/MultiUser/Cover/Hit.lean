module

public import Proof.MultiUser.Cover.MomentBound

@[expose] public section

/-!
# Hitting given values with uniform ones

`e` independent uniform values among `n` hit all of `i` given ones with probability
`hit n i e = ∑_m (-1)^m C(i, m) (1 - m / n)^e`, by inclusion and exclusion.
-/

namespace leanSphincs.MultiUser.Cover

/-- The probability that `e` uniform values among `n` hit all of `i` given ones. -/
def hit (n : ℚ) (i e : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (i + 1), (-1) ^ m * (i.choose m : ℚ) * (1 - m / n) ^ e

variable {β : Type} [Fintype β] [DecidableEq β]

/-- A uniform value avoids a set `C` with probability `1 - |C| / n`. -/
theorem mean_not_mem [Nonempty β] (C : Finset β) :
    mean (fun y : β => if y ∉ C then (1 : ℝ) else 0) = 1 - (C.card : ℝ) / Fintype.card β := by
  have hterm : ∀ y : β, (if y ∉ C then (1 : ℝ) else 0) = 1 - if y ∈ C then 1 else 0 :=
    fun y => by split_ifs <;> ring
  simp only [hterm, mean_sub, mean_const]
  simp [mean]

/-- Inclusion and exclusion over the given values that are missed. -/
theorem mean_forall_exists_eq [Nonempty β] (B : Finset β) (e : ℕ) :
    mean (fun x : Fin e → β => if ∀ b ∈ B, ∃ j, x j = b then (1 : ℝ) else 0) =
      ∑ C ∈ B.powerset, (-1 : ℝ) ^ C.card * (1 - (C.card : ℝ) / Fintype.card β) ^ e := by
  have hpoint : ∀ x : Fin e → β, (if ∀ b ∈ B, ∃ j, x j = b then (1 : ℝ) else 0) =
      ∑ C ∈ B.powerset, (-1 : ℝ) ^ C.card * ∏ j, (if x j ∉ C then (1 : ℝ) else 0) := by
    intro x
    have h1 : (if ∀ b ∈ B, ∃ j, x j = b then (1 : ℝ) else 0) =
        ∏ b ∈ B, (-(if ∀ j, x j ≠ b then (1 : ℝ) else 0) + 1) := by
      by_cases hall : ∀ b ∈ B, ∃ j, x j = b
      · rw [ite_eq_left hall]
        refine (Finset.prod_eq_one fun b hb => ?_).symm
        obtain ⟨j, hj⟩ := hall b hb
        rw [ite_eq_right fun hmiss => hmiss j hj]
        ring
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨b, hb, hmiss⟩ := hall
        refine (Finset.prod_eq_zero hb ?_).symm
        rw [ite_eq_left hmiss]
        ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.prod_const_one, mul_one]
    have h2 : ∏ b ∈ C, -(if ∀ j, x j ≠ b then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ C.card * ∏ b ∈ C, (if ∀ j, x j ≠ b then (1 : ℝ) else 0) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by ring
    have h3 : ∏ b ∈ C, (if ∀ j, x j ≠ b then (1 : ℝ) else 0) =
        ∏ j, (if x j ∉ C then (1 : ℝ) else 0) := by
      by_cases hall : ∀ b ∈ C, ∀ j, x j ≠ b
      · have hleft : ∏ b ∈ C, (if ∀ j, x j ≠ b then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun b hb => ite_eq_left (hall b hb)
        have hright : ∏ j, (if x j ∉ C then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun j _ => ite_eq_left fun hj => hall (x j) hj j rfl
        rw [hleft, hright]
      · push Not at hall
        obtain ⟨b, hb, j, hj⟩ := hall
        have hleft : ∏ b ∈ C, (if ∀ j, x j ≠ b then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hb (ite_eq_right fun hmiss => hmiss j hj)
        have hright : ∏ j, (if x j ∉ C then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (not_not.mpr (hj ▸ hb)))
        rw [hleft, hright]
    rw [h2, h3]
  simp only [hpoint]
  rw [mean_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [mean_const_mul, mean_prod_pi (fun _ y => if y ∉ C then (1 : ℝ) else 0), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mean_not_mem]

/-- The probability depends on the number of given values only. -/
theorem mean_forall_exists_eq_hit [Nonempty β] (B : Finset β) (e : ℕ) :
    mean (fun x : Fin e → β => if ∀ b ∈ B, ∃ j, x j = b then (1 : ℝ) else 0) =
      ((hit (Fintype.card β) B.card e : ℚ) : ℝ) := by
  rw [mean_forall_exists_eq,
    Finset.sum_powerset_apply_card
      (fun m => (-1 : ℝ) ^ m * (1 - (m : ℝ) / Fintype.card β) ^ e)]
  unfold hit
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- More given values than uniform ones are never all hit. -/
theorem hit_eq_zero [Nonempty β] {i e : ℕ} (hi : e < i) (hn : i ≤ Fintype.card β) :
    hit (Fintype.card β) i e = 0 := by
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset β))
    (by simpa using hn)
  have h := mean_forall_exists_eq_hit B e
  rw [hB] at h
  have hzero : ∀ x : Fin e → β, (if ∀ b ∈ B, ∃ j, x j = b then (1 : ℝ) else 0) = 0 := by
    intro x
    rw [ite_eq_right]
    intro hall
    have hsub : B ⊆ Finset.univ.image x := fun b hb => by
      obtain ⟨j, hj⟩ := hall b hb
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [hB, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  simp only [hzero] at h
  have h0 : ((hit (Fintype.card β) i e : ℚ) : ℝ) = 0 := by
    rw [← h]
    simp [mean]
  exact_mod_cast h0

end leanSphincs.MultiUser.Cover

end
