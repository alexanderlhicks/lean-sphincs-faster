module

public import Proof.MultiUser.Reduction.BridgeSteps
public import Proof.MultiUser.Plain
public import Proof.Own.Verify

@[expose] public section

/-!
# The game of the model and the game of the reduction, after key generation

With the keys fixed, the probability that the model's game is won after key generation
(`modelValue`: the forgery verifies, and the part of the log about its user has at most
`signatureLimit` entries and does not hold it) is at most the probability that the game of the
reduction with the hash budget `q + verifierHashCalls` is won with the request bound
`signatureLimit` (`modelValue_le`), for an adversary that makes at most `q` hash calls on every
path.

The budget of the game is never exceeded: the adversary's hash calls are at most `q`
(`advHashCalls`), the verification's at most `verifierHashCalls` (`verifyProg_cost`, from
`Security.verify_hashBound`); the signer's hash calls are not counted.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser RandomOracleModel Transfer Model

variable [Params] {N : ℕ}

/-- The verification makes at most `verifierHashCalls` hash calls of the unified world on every
path. -/
theorem verifyProg_cost (pk : PublicKey) (sm : SignedMessage) :
    QueryCostAtMost (simulateQ uHash (verifyProg pk sm)) (hashCost D Rng)
      Security.verifierHashCalls := by
  unfold verifyProg
  rw [simulateQ_comp]
  refine isWeightBound_simulateQ _ (fun _ => 1) _ (fun x => ?_)
    (Security.verify_hashBound pk sm.message sm.signature)
  change QueryCostAtMost (simulateQ uHash (liftM (SchemeHashSpec.query (.inl x)))) _ 1
  rw [simulateQ_spec_query]
  exact isWeightBound_map _ (isWeightBound_query (hashCost D Rng) (.inr (callInput (.inl x))))

/-- The queries of the adversary, in the two games. -/
theorem expectedValue_adversary_le (qH V : ℕ) (pk : Fin N → PublicKey)
    (sk : Fin N → Seeded.SecretKey) (hkeys : ∀ u, pk u = pkOfSecret (sk u)) {α : Type}
    (oa : OracleComp (ASpec N) α) (b : ℕ) (hb : QueryCostAtMost oa advHashCalls b)
    (g₁ : α × ModelState N → ℝ≥0∞) (g₂ : α × GState N → ℝ≥0∞)
    (hg : ∀ a b s₁ s₂, Related qH sk (b + V) s₁ s₂ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (s₁ : ModelState N) (s₂ : GState N) (hR : Related qH sk (b + V) s₁ s₂) :
    expectedValue (modelRunner.run (simulateQ (modelOracles sk) oa) s₁) g₁ ≤
      expectedValue ((gameRunner sk).run (simulateQ (gameOracles qH pk) oa) s₂) g₂ :=
  expectedValue_run_le_of_budget modelRunner (gameRunner sk) _ _ advHashCalls
    (fun b s₁ s₂ => Related qH sk (b + V) s₁ s₂)
    (fun t b _ _ hR hb => adversary_step qH V pk sk hkeys t b hR hb) g₁ g₂ hg oa b hb s₁ s₂ hR

/-- The hash calls of the verification, in the two games. -/
theorem expectedValue_verify_le (qH : ℕ) (sk : Fin N → Seeded.SecretKey) {α : Type}
    (oa : OracleComp UWorld α) (b : ℕ) (hb : QueryCostAtMost oa (hashCost D Rng) b)
    (g₁ : α × ModelState N → ℝ≥0∞) (g₂ : α × GState N → ℝ≥0∞)
    (hg : ∀ a b s₁ s₂, Related qH sk b s₁ s₂ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (s₁ : ModelState N) (s₂ : GState N) (hR : Related qH sk b s₁ s₂) :
    expectedValue (verifyRunner.run oa s₁) g₁ ≤
      expectedValue ((gameRunner sk).run (simulateQ (worldHandler (N := N) qH) oa) s₂) g₂ := by
  have h := expectedValue_run_le_of_budget verifyRunner (gameRunner sk) (QueryImpl.id' UWorld)
    (worldHandler (N := N) qH) (hashCost D Rng) (Related qH sk)
    (fun t b _ _ hR hb => verify_step qH sk t b hR hb) g₁ g₂ hg oa b hb s₁ s₂ hR
  rwa [simulateQ_id'] at h

/-- A forgery that wins the model from a state that corresponds to the game's state wins the
game. -/
theorem won_of_related (qH b : ℕ) (sk : Fin N → Seeded.SecretKey) (forgery : Fin N × SignedMessage)
    (verified : Bool) (s₁ : ModelState N) (s₂ : GState N) (hR : Related qH sk b s₁ s₂)
    (hwin : ((Rpm.scheme.users N).win s₁.1 forgery && verified) = true) :
    Won signatureLimit ((forgery, verified), s₂.1) := by
  obtain ⟨u, sm⟩ := forgery
  rw [Bool.and_eq_true] at hwin
  obtain ⟨hwin, hver⟩ := hwin
  change decide (SigningTranscript.Valid (userLog s₁.1 u) ∧
    ¬SigningTranscript.Contains (userLog s₁.1 u) sm) = true at hwin
  rw [decide_eq_true_iff] at hwin
  obtain ⟨hvalid, hfresh⟩ := hwin
  refine ⟨hver, hR.over, ?_, ?_⟩
  · intro hex
    unfold GameState.Exhausted GameState.requests at hex
    have h1 := hR.signed.countP_le (p := fun e => decide (e.1.1 = u))
    rw [List.countP_map] at h1
    have h2 : (userLog s₁.1 u).length = s₁.1.countP fun e => decide (e.1.1 = u) :=
      userLog_length s₁.1 u
    have h3 : (userLog s₁.1 u).length ≤ signatureLimit := hvalid
    have h4 : s₂.1.signed.countP ((fun e => decide (e.1.1 = u)) ∘ toEntry) =
        s₂.1.signed.countP fun e => decide (e.1.1 = u) := rfl
    dsimp only at hex
    omega
  · rintro ⟨e, he, h1, h2⟩
    refine hfresh ((exists_userLog_iff s₁.1 u sm.message sm.signature).mpr ⟨toEntry e,
      hR.signed.subset (List.mem_map_of_mem he), h1, h2⟩)

/-- The game of the model after key generation, from the cache `c`: the probability that the
forgery verifies under its user's public key and the part of the log about its user has at most
`signatureLimit` entries and does not hold it. -/
noncomputable def modelValue
    (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × SignedMessage))
    (pk : Fin N → PublicKey) (sk : Fin N → Seeded.SecretKey) (c : Eager.Cache D Rng) : ℝ≥0∞ :=
  expectedValue (modelRunner.run (simulateQ (modelOracles sk) (main pk)) ([], c)) fun fb =>
    expectedValue (verifyRunner.run (simulateQ uHash (verifyProg (pk fb.1.1) fb.1.2)) fb.2)
      fun vc => if ((Rpm.scheme.users N).win vc.2.1 fb.1 && vc.1) = true then 1 else 0

/-- **After key generation, the game of the reduction is won at least as often.** -/
theorem modelValue_le (q : ℕ)
    (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × SignedMessage))
    (pk : Fin N → PublicKey) (sk : Fin N → Seeded.SecretKey)
    (hkeys : ∀ u, pk u = pkOfSecret (sk u)) (hq : QueryCostAtMost (main pk) advHashCalls q)
    (c : Eager.Cache D Rng) :
    modelValue main pk sk c ≤
      Pr{let z ← (simulateQ (impl D Rng) (simulateQ (realImpl sk)
        (play (q + Security.verifierHashCalls) (uMain main) pk))).run c}[Won signatureLimit z.1] := by
  classical
  set qH := q + Security.verifierHashCalls
  rw [← expectedValue_ite_one]
  have hplay : expectedValue ((simulateQ (impl D Rng) (simulateQ (realImpl sk)
      (play qH (uMain main) pk))).run c) (fun z => if Won signatureLimit z.1 then (1 : ℝ≥0∞) else 0) =
      expectedValue ((gameRunner sk).run (simulateQ (gameOracles qH pk) (main pk)) ({}, c))
        fun fb => expectedValue ((gameRunner sk).run (simulateQ (worldHandler (N := N) qH)
          (simulateQ uHash (verifyProg (pk fb.1.1) fb.1.2))) fb.2) fun vc =>
            if Won signatureLimit ((fb.1, vc.1), vc.2.1) then (1 : ℝ≥0∞) else 0 := by
    have h : ∀ (X : StateT (GameState N) (OracleComp (GameSpec N)) ((Fin N × SignedMessage) × Bool)),
        expectedValue ((simulateQ (impl D Rng) (simulateQ (realImpl sk) (X.run {}))).run c)
          (fun z => if Won signatureLimit z.1 then (1 : ℝ≥0∞) else 0) =
        expectedValue ((gameRunner sk).run X ({}, c))
          (fun w => if Won signatureLimit (w.1, w.2.1) then (1 : ℝ≥0∞) else 0) := by
      intro X
      simp only [gameRunner, expectedValue_map]
    unfold play
    rw [h]
    simp only [(gameRunner sk).run_bind, (gameRunner sk).run_pure, expectedValue_bind,
      expectedValue_pure, uMain, simulateQ_gameOracles]
  rw [hplay]
  unfold modelValue
  refine expectedValue_adversary_le qH Security.verifierHashCalls pk sk hkeys (main pk) q hq _ _
    ?_ _ _ ?_
  · intro forgery b s₁ s₂ hR
    refine expectedValue_verify_le qH sk _ Security.verifierHashCalls (verifyProg_cost _ _) _ _
      ?_ s₁ s₂ (hR.mono (Nat.le_add_left _ _))
    intro verified b' t₁ t₂ hT
    by_cases hwin : ((Rpm.scheme.users N).win t₁.1 forgery && verified) = true
    · rw [ite_eq_left hwin, ite_eq_left (won_of_related qH b' sk forgery verified t₁ t₂ hT hwin)]
    · rw [ite_eq_right hwin]
      exact bot_le
  · exact (related_init qH sk c).mono (le_of_eq rfl)

end leanSphincs.MultiUser.Core

end
