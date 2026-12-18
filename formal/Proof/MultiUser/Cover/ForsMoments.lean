module

public import Proof.MultiUser.Cover.Hit
public import Proof.MultiUser.Cover.Certificate
public import Proof.MultiUser.Cover.Relations

@[expose] public section

/-!
# The moments of what FORS covers at one instance

The `p`-th power of the covered fraction is the probability that `p` independent selections are
all covered. The trees are independent, and in one tree `p` uniform leaves are all among the
`ℓ` opened ones with probability `treeMoment a p ℓ`: sum over the sets `C` of leaves that the
opened ones miss, and then over the leaves that the `p` uniform ones hit.
-/

namespace leanSphincs.MultiUser.Cover

section Hit

variable {β : Type} [Fintype β] [DecidableEq β]

/-- `p` uniform values are all among `ℓ` other uniform ones. -/
theorem mean_mean_forall_exists [Nonempty β] (p ℓ : ℕ) :
    (mean fun targets : Fin p → β => mean fun values : Fin ℓ → β =>
      if ∀ q, ∃ j, values j = targets q then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range (p + 1), (-1 : ℝ) ^ i * ((Fintype.card β).choose i : ℝ) *
        (1 - (i : ℝ) / Fintype.card β) ^ ℓ * ((hit (Fintype.card β) i p : ℚ) : ℝ) := by
  classical
  -- over the values, for given targets: inclusion and exclusion over the missed targets
  have hinner : ∀ targets : Fin p → β, (mean fun values : Fin ℓ → β =>
      if ∀ q, ∃ j, values j = targets q then (1 : ℝ) else 0) =
      ∑ C : Finset β, (if ∀ b ∈ C, ∃ q, targets q = b then (1 : ℝ) else 0) *
        ((-1 : ℝ) ^ C.card * (1 - (C.card : ℝ) / Fintype.card β) ^ ℓ) := by
    intro targets
    have hset : ∀ values : Fin ℓ → β, (if ∀ q, ∃ j, values j = targets q then (1 : ℝ) else 0) =
        if ∀ b ∈ Finset.univ.image targets, ∃ j, values j = b then (1 : ℝ) else 0 := by
      intro values
      refine if_congr ⟨fun h b hb => ?_, fun h q => h _ (Finset.mem_image_of_mem _
        (Finset.mem_univ q))⟩ rfl rfl
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hb
      exact h q
    simp only [hset]
    rw [mean_forall_exists_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun C : Finset β => ∀ b ∈ C, ∃ q, targets q = b)]
    have hzero : ∑ C ∈ Finset.univ.filter (fun C : Finset β => ¬ ∀ b ∈ C, ∃ q, targets q = b),
        (if ∀ b ∈ C, ∃ q, targets q = b then (1 : ℝ) else 0) *
          ((-1 : ℝ) ^ C.card * (1 - (C.card : ℝ) / Fintype.card β) ^ ℓ) = 0 :=
      Finset.sum_eq_zero fun C hC => by rw [ite_eq_right (Finset.mem_filter.mp hC).2, zero_mul]
    rw [hzero, add_zero]
    have hpow : (Finset.univ.image targets).powerset =
        Finset.univ.filter (fun C : Finset β => ∀ b ∈ C, ∃ q, targets q = b) := by
      ext C
      rw [Finset.mem_powerset, Finset.mem_filter]
      refine ⟨fun h => ⟨Finset.mem_univ _, fun b hb => ?_⟩, fun h b hb => ?_⟩
      · obtain ⟨q, -, hq⟩ := Finset.mem_image.mp (h hb)
        exact ⟨q, hq⟩
      · obtain ⟨q, hq⟩ := h.2 b hb
        exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩
    rw [hpow]
    exact Finset.sum_congr rfl fun C hC => by rw [ite_eq_left (Finset.mem_filter.mp hC).2, one_mul]
  simp only [hinner]
  rw [mean_sum]
  simp only [mean_mul_const, mean_forall_exists_eq_hit]
  -- by the number of missed values
  have hcard := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset β))
    (fun m => ((hit (Fintype.card β) m p : ℚ) : ℝ) *
      ((-1 : ℝ) ^ m * (1 - (m : ℝ) / Fintype.card β) ^ ℓ))
  rw [Finset.powerset_univ] at hcard
  rw [hcard, Finset.card_univ]
  have hterm : ∀ m, p < m → (Fintype.card β).choose m • (((hit (Fintype.card β) m p : ℚ) : ℝ) *
      ((-1 : ℝ) ^ m * (1 - (m : ℝ) / Fintype.card β) ^ ℓ)) = 0 := by
    intro m hm
    rcases Nat.lt_or_ge (Fintype.card β) m with h | h
    · rw [Nat.choose_eq_zero_of_lt h, zero_smul]
    · rw [hit_eq_zero hm h]
      simp
  have hmain : ∑ m ∈ Finset.range (Fintype.card β + 1), (Fintype.card β).choose m •
        (((hit (Fintype.card β) m p : ℚ) : ℝ) *
          ((-1 : ℝ) ^ m * (1 - (m : ℝ) / Fintype.card β) ^ ℓ)) =
      ∑ m ∈ Finset.range (p + 1), (Fintype.card β).choose m •
        (((hit (Fintype.card β) m p : ℚ) : ℝ) *
          ((-1 : ℝ) ^ m * (1 - (m : ℝ) / Fintype.card β) ^ ℓ)) := by
    rcases le_total (Fintype.card β) p with h | h
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun m _ hm => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hm), zero_smul]
    · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun m _ hm => ?_).symm
      exact hterm m (by simpa using hm)
  rw [hmain]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]
  ring

end Hit

namespace Fors

open leanSphincs.MultiUser.Fors (Covers)

/-- The probability that `p` uniform leaves of a tree of height `a` are all among the leaves
that `ℓ` signatures open. -/
def treeMoment (a p ℓ : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (p + 1), (-1) ^ i * (((2 ^ a).descFactorial i : ℚ) / i.factorial) *
    (1 - i / 2 ^ a) ^ ℓ * hit (2 ^ a) i p

variable {k a : ℕ}

/-- **The moments of what `ℓ` signatures cover.** -/
theorem selectionMean_instanceFraction_pow (p ℓ : ℕ) :
    selectionMean ℓ (fun O => instanceFraction (Covers (k := k) (a := a)) O ^ p) =
      ((treeMoment a p ℓ : ℚ) : ℝ) ^ k := by
  classical
  unfold selectionMean
  simp only [instanceFraction_pow]
  -- one tree
  have htree : (mean fun targets : Fin p → Fin (2 ^ a) => mean fun leaves : Fin ℓ → Fin (2 ^ a) =>
      if ∀ q, ∃ j, leaves j = targets q then (1 : ℝ) else 0) = ((treeMoment a p ℓ : ℚ) : ℝ) := by
    rw [mean_mean_forall_exists]
    unfold treeMoment
    push_cast
    simp only [Fintype.card_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hchoose : (((2 ^ a).choose i : ℕ) : ℝ) =
        ((2 ^ a).descFactorial i : ℝ) / (i.factorial : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp
    rw [hchoose]
    push_cast
    ring
  -- the trees are independent
  rw [← mean_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin ℓ) => Fin (2 ^ a))]
  have hswap : ∀ leaves : Fin k → Fin ℓ → Fin (2 ^ a),
      (mean fun targets : Fin p → Fin k → Fin (2 ^ a) =>
        if ∀ q, Covers (List.ofFn
          ((Equiv.piComm fun (_ : Fin k) (_ : Fin ℓ) => Fin (2 ^ a)) leaves)) (targets q)
        then (1 : ℝ) else 0) =
      ∏ κ, mean fun targets : Fin p → Fin (2 ^ a) =>
        if ∀ q, ∃ j, leaves κ j = targets q then (1 : ℝ) else 0 := by
    intro leaves
    rw [← mean_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin p) => Fin (2 ^ a)),
      ← mean_prod_pi (fun κ (targets : Fin p → Fin (2 ^ a)) =>
        if ∀ q, ∃ j, leaves κ j = targets q then (1 : ℝ) else 0)]
    refine congrArg mean (funext fun targets => ?_)
    by_cases hall : ∀ κ q, ∃ j, leaves κ j = targets κ q
    · rw [Finset.prod_eq_one fun κ _ => ite_eq_left (hall κ), ite_eq_left]
      intro q κ
      obtain ⟨j, hj⟩ := hall κ q
      exact ⟨fun κ' => leaves κ' j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩
    · push Not at hall
      obtain ⟨κ, q, hmiss⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ κ) (ite_eq_right fun h => by
        obtain ⟨j, hj⟩ := h q
        exact hmiss j hj), ite_eq_right]
      intro hcov
      obtain ⟨s, hs, hsκ⟩ := hcov q κ
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
      exact hmiss j hsκ
  simp only [hswap]
  rw [mean_prod_pi (fun _ (leaves : Fin ℓ → Fin (2 ^ a)) =>
    mean fun targets : Fin p → Fin (2 ^ a) =>
      if ∀ q, ∃ j, leaves j = targets q then (1 : ℝ) else 0), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mean_comm, htree]

end Fors

end leanSphincs.MultiUser.Cover

namespace leanSphincs.MultiUser.Cover.Fors

open leanSphincs.MultiUser.Fors (Covers)

/-- The moments of what `ℓ` signatures cover, for FORS with `k` trees of height `a`. -/
def momentTable (k a ℓ j : ℕ) : ℚ := treeMoment a j ℓ ^ k

/-- **FORS among `2^ν` users**, from a table that lies above its moments and a certificate. -/
theorem coverMax_le {k a : ℕ} {table : List (List (ℕ × ℕ))}
    (htable : TableAbove (momentTable k a) table) {h b ν r : ℕ} {t : Tuning} {q : ℚ}
    (hc : Certificate table h b ν r t q) :
    coverMax (Covers (k := k) (a := a)) h b (2 ^ ν) r ≤ ENNReal.ofReal (q : ℝ) :=
  coverMax_le_of_certificate Covers leanSphincs.MultiUser.Fors.covers_mono (momentTable k a)
    (fun ℓ j => by
      rw [selectionMean_instanceFraction_pow]
      simp [momentTable])
    htable hc

end leanSphincs.MultiUser.Cover.Fors

end
