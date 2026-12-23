module

public import Proof.MultiUser.Infrastructure.Average
public import Proof.MultiUser.Cover.Covered

@[expose] public section

/-!
# Signatures falling on instances

`r` signatures fall on instances uniformly and independently, each with a uniform selection.
What is opened in different instances is negatively dependent: for functions that grow with what
is opened, the expectation of their product over the instances is at most the product of their
expectations. The proof adds the signatures one at a time.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

section Average

variable {α β : Type} [Fintype α] [Fintype β]

/-- The average over a product is the average of the averages. -/
theorem average_prod (f : α × β → ℝ≥0∞) :
    average f = average fun x => average fun y => f (x, y) := by
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul]
  rw [mul_assoc, ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm (_)⁻¹ (_)⁻¹]

/-- The average over `r + 1` values: over the first, then over the others. -/
theorem average_fin_succ {r : ℕ} (f : (Fin (r + 1) → α) → ℝ≥0∞) :
    average f = average fun x => average fun rest : Fin r → α => f (Fin.cons x rest) := by
  rw [← average_equiv (Fin.consEquiv fun _ : Fin (r + 1) => α) f, average_prod]
  rfl

theorem average_mul_const (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    average (fun x => f x * c) = average f * c := by
  simp only [mul_comm _ c, average_const_mul]

end Average

/-- A product of sums is at least the product of the first terms plus what one second term
adds. -/
theorem prod_add_sum_mul_prod_erase_le {ι : Type} [DecidableEq ι] (s : Finset ι)
    (a x : ι → ℝ≥0∞) :
    ∏ i ∈ s, a i + ∑ j ∈ s, x j * ∏ i ∈ s.erase j, a i ≤ ∏ i ∈ s, (a i + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk,
      Finset.erase_insert hk]
    have hsum : ∑ j ∈ s, x j * ∏ i ∈ (insert k s).erase j, a i =
        a k * ∑ j ∈ s, x j * ∏ i ∈ s.erase j, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      rw [Finset.erase_insert_of_ne (Ne.symm hjk), Finset.prod_insert (by
        simp [hk])]
      ring
    rw [hsum]
    calc a k * ∏ i ∈ s, a i + (x k * ∏ i ∈ s, a i + a k * ∑ j ∈ s, x j * ∏ i ∈ s.erase j, a i)
        = a k * (∏ i ∈ s, a i + ∑ j ∈ s, x j * ∏ i ∈ s.erase j, a i) + x k * ∏ i ∈ s, a i := by
          ring
      _ ≤ a k * ∏ i ∈ s, (a i + x i) + x k * ∏ i ∈ s, (a i + x i) := by
          gcongr
          exact le_self_add
      _ = (a k + x k) * ∏ i ∈ s, (a i + x i) := by ring

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

omit [Fintype I] [Fintype S] in
theorem openedAt_cons (digest : I × S) (signatures : List (I × S)) (i : I) :
    openedAt (digest :: signatures) i =
      if digest.1 = i then digest.2 :: openedAt signatures i else openedAt signatures i := by
  by_cases h : digest.1 = i <;> simp [openedAt, h]

/-- **Negative dependence of the instances.** For functions that grow with what is opened, the
expectation of the product over the instances is at most the product of the expectations. -/
theorem average_prod_le_prod_average [Nonempty I] [Nonempty S] (r : ℕ)
    (g : I → List S → ℝ≥0∞) (hmono : ∀ i L L', L ⊆ L' → g i L ≤ g i L') :
    average (fun digests : Fin r → I × S => ∏ i, g i (openedAt (List.ofFn digests) i)) ≤
      ∏ i, average (fun digests : Fin r → I × S => g i (openedAt (List.ofFn digests) i)) := by
  induction r generalizing g with
  | zero =>
    simp [average]
  | succ r ih =>
    -- what the first signature does to the function of instance `i`
    let shift : I × S → I → List S → ℝ≥0∞ := fun digest i L =>
      if digest.1 = i then g i (digest.2 :: L) else g i L
    have hshift : ∀ digest i L L', L ⊆ L' → shift digest i L ≤ shift digest i L' := by
      intro digest i L L' hsub
      simp only [shift]
      split_ifs
      · exact hmono i _ _ (List.cons_subset_cons _ hsub)
      · exact hmono i _ _ hsub
    have hopen : ∀ (digest : I × S) (rest : Fin r → I × S) (i : I),
        g i (openedAt (List.ofFn (Fin.cons digest rest : Fin (r + 1) → I × S)) i) =
          shift digest i (openedAt (List.ofFn rest) i) := by
      intro digest rest i
      simp only [shift, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, openedAt_cons]
      split_ifs <;> rfl
    -- `a i`: the expectation without the first signature; `b i`: with it on instance `i`
    set a : I → ℝ≥0∞ := fun i =>
      average fun rest : Fin r → I × S => g i (openedAt (List.ofFn rest) i) with ha
    set b : I → ℝ≥0∞ := fun i =>
      average fun s : S => average fun rest : Fin r → I × S =>
        g i (s :: openedAt (List.ofFn rest) i) with hb
    have hab : ∀ i, a i ≤ b i := fun i =>
      (average_const (α := S) (a i)).ge.trans
        (average_mono fun s => average_mono fun rest => hmono i _ _ (List.subset_cons_self _ _))
    choose e he using fun i => exists_add_of_le (hab i)
    have hM : (Fintype.card I : ℝ≥0∞) ≠ 0 := by simp
    have hM' : (Fintype.card I : ℝ≥0∞) ≠ ⊤ := by simp
    -- the expectation of one instance
    have hone : ∀ i, average (fun digests : Fin (r + 1) → I × S =>
        g i (openedAt (List.ofFn digests) i)) = a i + e i / Fintype.card I := by
      intro i
      rw [average_fin_succ, average_prod]
      simp only [hopen, shift]
      have hinner : ∀ j : I, (average fun s : S => average fun rest : Fin r → I × S =>
          if j = i then g i (s :: openedAt (List.ofFn rest) i)
          else g i (openedAt (List.ofFn rest) i)) = a i + if j = i then e i else 0 := by
        intro j
        by_cases hj : j = i
        · simp [hj, ← he, hb]
        · simp [hj, ha, average_const]
      simp only [hinner]
      simp only [average, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [ENNReal.add_div, mul_comm, mul_div_assoc, ENNReal.div_self hM hM', mul_one]
    -- the expectation of the product
    calc average (fun digests : Fin (r + 1) → I × S =>
          ∏ i, g i (openedAt (List.ofFn digests) i))
        = average fun digest : I × S => average fun rest : Fin r → I × S =>
            ∏ i, shift digest i (openedAt (List.ofFn rest) i) := by
          rw [average_fin_succ]
          simp only [hopen]
      _ ≤ average fun digest : I × S =>
            ∏ i, average fun rest : Fin r → I × S => shift digest i (openedAt (List.ofFn rest) i) :=
          average_mono fun digest => ih (shift digest) (hshift digest)
      _ = average fun j : I => average fun s : S =>
            (average fun rest : Fin r → I × S => g j (s :: openedAt (List.ofFn rest) j)) *
              ∏ i ∈ Finset.univ.erase j, a i := by
          rw [average_prod]
          refine congrArg average (funext fun j => congrArg average (funext fun s => ?_))
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [shift, ite_true]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : j ≠ i := fun h => (Finset.ne_of_mem_erase hi) h.symm
          simp [hij, ha]
      _ = average fun j : I => b j * ∏ i ∈ Finset.univ.erase j, a i := by
          refine congrArg average (funext fun j => ?_)
          rw [average_mul_const]
      _ = ∏ i, a i + ∑ j, (e j / Fintype.card I) * ∏ i ∈ Finset.univ.erase j, a i := by
          have hterm : ∀ j, b j * ∏ i ∈ Finset.univ.erase j, a i =
              ∏ i, a i + e j * ∏ i ∈ Finset.univ.erase j, a i := by
            intro j
            rw [he j, add_mul, Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j)]
          simp only [average, hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          rw [ENNReal.add_div, mul_comm (Fintype.card I : ℝ≥0∞), mul_div_assoc,
            ENNReal.div_self hM hM', mul_one, div_eq_mul_inv, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [div_eq_mul_inv, mul_right_comm]
      _ ≤ ∏ i, (a i + e i / Fintype.card I) := prod_add_sum_mul_prod_erase_le _ _ _
      _ = ∏ i, average (fun digests : Fin (r + 1) → I × S =>
            g i (openedAt (List.ofFn digests) i)) :=
          Finset.prod_congr rfl fun i _ => (hone i).symm

end leanSphincs.MultiUser.Cover

end
