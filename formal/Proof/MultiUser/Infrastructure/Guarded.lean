module

public import Proof.MultiUser.Infrastructure.Handlers

@[expose] public section

/-!
# Potentials along a simulation, on the states that satisfy an invariant

A potential need not decrease from every state: it is enough that it does not increase, in
expectation, from the states that satisfy an invariant which every query keeps.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-- A potential that no query increases in expectation, from the states of an invariant that
every query keeps, is not increased by a whole run from such a state. -/
theorem expectedValue_simulateQ_le_of_inv (impl : QueryImpl spec (StateT σ ProbComp))
    (Inv : σ → Prop) (hinv : QueryImpl.PreservesInv impl Inv) (Φ : σ → ℝ≥0∞)
    (hstep : ∀ t s, Inv s → expectedValue ((impl t).run s) (fun z => Φ z.2) ≤ Φ s)
    (oa : OracleComp spec α) (s : σ) (hs : Inv s) :
    expectedValue ((simulateQ impl oa).run s) (fun z => Φ z.2) ≤ Φ s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    rw [simulateQ_run_query_bind, expectedValue_bind]
    exact (expectedValue_mono_of_support fun u hu => ih u.1 u.2 (hinv t s hs u hu)).trans
      (hstep t s hs)

/-- The same, for a function of the result that the potential bounds on the states of the
invariant. -/
theorem expectedValue_simulateQ_le_of_inv' (impl : QueryImpl spec (StateT σ ProbComp))
    (Inv : σ → Prop) (hinv : QueryImpl.PreservesInv impl Inv) (Φ : σ → ℝ≥0∞)
    (hstep : ∀ t s, Inv s → expectedValue ((impl t).run s) (fun z => Φ z.2) ≤ Φ s)
    (oa : OracleComp spec α) (s : σ) (hs : Inv s) (f : α × σ → ℝ≥0∞)
    (hf : ∀ z, Inv z.2 → f z ≤ Φ z.2) :
    expectedValue ((simulateQ impl oa).run s) f ≤ Φ s :=
  (expectedValue_mono_of_support fun z hz =>
    hf z (OracleComp.simulateQ_run_preservesInv impl Inv hinv oa s hs z hz)).trans
    (expectedValue_simulateQ_le_of_inv impl Inv hinv Φ hstep oa s hs)

end leanSphincs.MultiUser

end
