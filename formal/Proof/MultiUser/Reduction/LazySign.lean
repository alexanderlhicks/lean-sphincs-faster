module

public import Proof.MultiUser.Reduction.LazyInvariant

@[expose] public section

/-!
# A signature with the lazy table: what it leaves as it is

A signature of the game is the base randomizer of its request, then the scan of the candidates
`R0, R0 + 1, …` (one call of the message digest each) and, at the candidate found, the digest (the
same call again) and the tail (`signVia_eq`, `Reduction/SignFrame.lean`). Under the lazy table a call
of the message digest is a plain call of the random oracle: it reveals nothing, makes no guess,
leaves the flag, and changes the random oracle at its own input only (`of_mem_lazyHash_digest`). The
base randomizer and the tail only reveal.

So a signature changes neither the cost of the guesses nor the flag (`cost_flag_of_mem_signVia`).
More generally, a relation between states that the calls of the message digest and the tail keep,
and that the base randomizer keeps, holds between the start and the end of a signature
(`rel_of_mem_signVia`); a potential that the calls of the message digest keep and that the walk and
the tail do not raise in expectation is not raised by a signature (`expectedValue_signVia_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

/-- A call of the message digest in the game with the lazy table is a hash call of the
simulator. -/
theorem lazyGame_digest (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    lazyGame (N := N) (.inl (.inr (.inl (messageDigestInput P root m R)))) =
      lazyHash (builder N).graph (digestIn P root m R) :=
  lazyGame_hash _

/-! ## Relations kept along a signature -/

section Rel

variable (Rel : SimState N → SimState N → Prop)

/-- **A relation along the scan.** If every state is related to itself, the relation composes, and
the calls of the message digest and the tails keep it, then the scan from any candidate on keeps
it. -/
theorem rel_of_mem_signFrom (hrefl : ∀ z, Rel z z)
    (htrans : ∀ z₁ z₂ z₃, Rel z₁ z₂ → Rel z₂ z₃ → Rel z₁ z₃)
    (hdig : ∀ P root m R z, ∀ w ∈ support ((lazyHash (builder N).graph (digestIn P root m R)).run z),
      Rel z w.2)
    (htail : ∀ u i sel z, ∀ w ∈ support ((simulateQ (lazySim (builder N).graph)
      (revealTail u i sel)).run z), Rel z w.2)
    (pk₀ : PublicKey) (u : Fin N) (m : Message) :
    ∀ (n : ℕ) (R : Randomness) (z : SimState N),
      ∀ w ∈ support ((simulateQ lazyGame (signFrom pk₀ u m n R)).run z), Rel z w.2
  | 0, R, z, w, hw => by
    rw [run_signFrom_zero, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hrefl z
  | n + 1, R, z, w, hw => by
    rw [run_signFrom_succ, mem_support_bind_iff] at hw
    obtain ⟨w1, hw1, hw⟩ := hw
    rw [lazyGame_digest] at hw1
    have h1 := hdig _ _ _ _ z w1 hw1
    split_ifs at hw
    · rw [run_signEnd, mem_support_bind_iff] at hw
      obtain ⟨w2, hw2, hw⟩ := hw
      rw [lazyGame_digest] at hw2
      have h2 := hdig _ _ _ _ w1.2 w2 hw2
      rw [support_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact htrans _ _ _ h1 (htrans _ _ _ h2 (htail _ _ _ w2.2 v hv))
    · exact htrans _ _ _ h1 (rel_of_mem_signFrom hrefl htrans hdig htail pk₀ u m n (R + 1) w1.2 w hw)

/-- **A relation along a signature**: kept by the base randomizer, the calls of the message
digest and the tails. -/
theorem rel_of_mem_signVia (hrefl : ∀ z, Rel z z)
    (htrans : ∀ z₁ z₂ z₃, Rel z₁ z₂ → Rel z₂ z₃ → Rel z₁ z₃)
    (hwalk : ∀ u m z, ∀ w ∈ support ((simulateQ (lazySim (builder N).graph)
      (revealWalk u m)).run z), Rel z w.2)
    (hdig : ∀ P root m R z, ∀ w ∈ support ((lazyHash (builder N).graph (digestIn P root m R)).run z),
      Rel z w.2)
    (htail : ∀ u i sel z, ∀ w ∈ support ((simulateQ (lazySim (builder N).graph)
      (revealTail u i sel)).run z), Rel z w.2)
    {pk₀ : PublicKey} {u : Fin N} {m : Message} {z : SimState N}
    {w : Option (Signature × Index × Sel) × SimState N}
    (hw : w ∈ support ((simulateQ lazyGame (signVia pk₀ u m)).run z)) : Rel z w.2 := by
  rw [run_signVia, mem_support_bind_iff] at hw
  obtain ⟨w1, hw1, hw⟩ := hw
  exact htrans _ _ _ (hwalk u m z w1 hw1)
    (rel_of_mem_signFrom Rel hrefl htrans hdig htail pk₀ u m _ _ _ w hw)

end Rel

/-! ## Potentials along a signature -/

section Pot

variable (I : SimState N → Prop) (Φ : SimState N → ℝ≥0∞)

/-- **A potential along the scan.** If the calls of the message digest keep the invariant `I` and
the potential, and the tails do not raise the potential in expectation from `I`, then neither does
the scan from any candidate on. -/
theorem expectedValue_lazySignFrom_le
    (hdig : ∀ P root m R z, I z →
      ∀ w ∈ support ((lazyHash (builder N).graph (digestIn P root m R)).run z), I w.2 ∧ Φ w.2 = Φ z)
    (htail : ∀ u i sel z, I z → expectedValue ((simulateQ (lazySim (builder N).graph)
      (revealTail u i sel)).run z) (fun w => Φ w.2) ≤ Φ z)
    (pk₀ : PublicKey) (u : Fin N) (m : Message) :
    ∀ (n : ℕ) (R : Randomness) (z : SimState N), I z →
      expectedValue ((simulateQ lazyGame (signFrom pk₀ u m n R)).run z) (fun w => Φ w.2) ≤ Φ z
  | 0, R, z, _ => by
    rw [run_signFrom_zero, expectedValue_pure]
  | n + 1, R, z, hz => by
    rw [run_signFrom_succ, expectedValue_bind, lazyGame_digest]
    refine expectedValue_le_of_mem_support fun w1 hw1 => ?_
    obtain ⟨hI1, hΦ1⟩ := hdig _ _ _ _ z hz w1 hw1
    rw [← hΦ1]
    split_ifs
    · rw [run_signEnd, expectedValue_bind, lazyGame_digest]
      refine expectedValue_le_of_mem_support fun w2 hw2 => ?_
      obtain ⟨hI2, hΦ2⟩ := hdig _ _ _ _ w1.2 hI1 w2 hw2
      rw [← hΦ2, expectedValue_map]
      exact htail _ _ _ w2.2 hI2
    · exact expectedValue_lazySignFrom_le hdig htail pk₀ u m n (R + 1) w1.2 hI1

/-- **A potential along a signature**: the base randomizer keeps the invariant and does not raise
the potential, the calls of the message digest keep both, the tails do not raise the potential in
expectation. -/
theorem expectedValue_signVia_le
    (hwalk : ∀ u m z, I z → ∀ w ∈ support ((simulateQ (lazySim (builder N).graph)
      (revealWalk u m)).run z), I w.2 ∧ Φ w.2 ≤ Φ z)
    (hdig : ∀ P root m R z, I z →
      ∀ w ∈ support ((lazyHash (builder N).graph (digestIn P root m R)).run z), I w.2 ∧ Φ w.2 = Φ z)
    (htail : ∀ u i sel z, I z → expectedValue ((simulateQ (lazySim (builder N).graph)
      (revealTail u i sel)).run z) (fun w => Φ w.2) ≤ Φ z)
    (pk₀ : PublicKey) (u : Fin N) (m : Message) {z : SimState N} (hz : I z) :
    expectedValue ((simulateQ lazyGame (signVia pk₀ u m)).run z) (fun w => Φ w.2) ≤ Φ z := by
  rw [run_signVia, expectedValue_bind]
  refine expectedValue_le_of_mem_support fun w1 hw1 => ?_
  obtain ⟨hI1, hΦ1⟩ := hwalk u m z hz w1 hw1
  exact (expectedValue_lazySignFrom_le I Φ hdig htail pk₀ u m _ _ w1.2 hI1).trans hΦ1

end Pot

/-! ## The cost and the flag -/

/-- **A signature changes neither the cost of the guesses nor the flag.** -/
theorem cost_flag_of_mem_signVia {pk₀ : PublicKey} {u : Fin N} {m : Message} {z : SimState N}
    {w : Option (Signature × Index × Sel) × SimState N}
    (hw : w ∈ support ((simulateQ lazyGame (signVia pk₀ u m)).run z)) :
    w.2.2.cost = z.2.cost ∧ w.2.1.flag = z.1.flag := by
  refine rel_of_mem_signVia (fun z w => w.2.cost = z.2.cost ∧ w.1.flag = z.1.flag)
    (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩)
    (fun u m z w hw => ?_) (fun P root m R z w hw => ?_) (fun u i sel z w hw => ?_) hw
  · obtain ⟨T, hT⟩ := exists_knownT w.2.2.known
    have h := of_mem_lazy_revealWalk hw hT
    rw [h]
    exact ⟨revealAllT_cost _ _ _, rfl⟩
  · obtain ⟨-, hc, -, hf, -⟩ := of_mem_lazyHash_digest P root m R hw
    exact ⟨hc, hf⟩
  · obtain ⟨T, hT⟩ := exists_knownT w.2.2.known
    have h := of_mem_lazy_revealTail hw hT
    rw [h]
    exact ⟨revealAllT_cost _ _ _, rfl⟩

end leanSphincs.MultiUser.Core

end
