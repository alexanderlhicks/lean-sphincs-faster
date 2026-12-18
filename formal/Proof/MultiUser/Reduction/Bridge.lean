module

public import Proof.MultiUser.Reduction.BridgeKeys

@[expose] public section

/-!
# From the random-oracle experiment of `N` users to the game of the reduction

For an adversary of the random-oracle experiment of `N` users of `Rpm.scheme` that itself makes at
most `q` hash calls on every path, the probability that it wins is at most the probability that
`uMain main` (its queries through `splitAdv`) wins the game of the reduction with the hash budget
`q + verifierHashCalls` and the request bound `signatureLimit`, on the average over the seeds of the
users (`romWin_le_average_seededGame`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser leanSphincs.MultiUser.Cover RandomOracleModel Transfer Model

variable [Params] {N : ℕ}

/-- **From the random-oracle experiment to the game of the reduction.** -/
theorem romWin_le_average_seededGame (q : ℕ)
    (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × SignedMessage))
    (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q) :
    Pr{let r ← romExperiment shakePrefix (Rpm.scheme.users N) main}[r.1 = true] ≤
      average fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng)
          (seededGame (q + Security.verifierHashCalls) (uMain main) seeds)).run ∅}[
            Won signatureLimit z.1] := by
  classical
  rw [prob_romExperiment_eq_unified]
  unfold RandomOracleModel.run
  rw [StateT.run'_eq, prEvent_map, ← expectedValue_ite_one]
  unfold romGame
  simp only [simulateQ_bind, StateT.run_bind, expectedValue_bind, simulateQ_splitImpl_liftM,
    simulateQ_splitImpl_hashW, simulateQ_pure, StateT.run_pure, expectedValue_pure]
  have hsample : (simulateQ (impl D Rng)
      (liftM (Rpm.scheme.users N).sample : OracleComp UWorld _)).run ∅ =
        (fun x => (x, ∅)) <$> (Fin.mOfFn N fun _ => sampleMasterSeed) := by
    unfold impl
    exact roSim.run_liftM _ _ _
  rw [hsample, expectedValue_map, expectedValue_mOfFn_sample]
  refine average_mono fun seeds => ?_
  have hkeys : (Rpm.scheme.users N).keygen seeds = splitKeys <$> Fin.mOfFn N fun u =>
      (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _) := rfl
  rw [hkeys, simulateQ_map, simulateQ_mOfFn, simulateQ_map, StateT.run_map, expectedValue_map]
  unfold seededGame
  rw [simulateQ_bind, StateT.run_bind, ← expectedValue_ite_one, expectedValue_bind]
  refine expectedValue_mono_of_support fun w hw => ?_
  have key := modelValue_le q main (fun u => (w.1 u).1) (fun u => (w.1 u).2)
    (publicKey_of_mem_support_keys seeds ∅ w hw) (hq _) w.2
  rw [expectedValue_ite_one]
  refine le_trans (le_of_eq ?_) key
  simp only [modelValue, modelRunner, verifyRunner, expectedValue_map, splitKeys, List.nil_append]
  rfl

end leanSphincs.MultiUser.Core

end
