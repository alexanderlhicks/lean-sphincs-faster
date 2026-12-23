module

public import Proof.MultiUser.Reduction.Runners

@[expose] public section

/-!
# The game of the model and the game of the reduction, query by query

The states of the two games correspond (`Related qH sk b`): one cache, the game of the reduction
has not exceeded its hash budget and has room for `b` more hash calls, it recorded only requests
that the log of the model holds (as a sublist: each answered request once, in order), and every
request in the log of the model is signed again with the same answer and no change from every
later cache.

Every query keeps the correspondence (`world_step`, `sign_step`, `verify_step`):

* a sample or a hash call is answered alike; a hash call takes one unit of the budget;
* a new signing request is signed alike: the game's two queries to the keys make the signature of
  the scheme (`simulateQ_realImpl_signVia`);
* a signing request that the game answered before is signed again in the model; the signer calls
  the hash oracle only and every answer that it needs is in the cache, so it returns the same
  signature and changes nothing (`run_uHash_replay`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser RandomOracleModel Transfer Model

variable [Params] {N : ℕ}

/-- An answered request of the game as an entry of the log of the model. -/
def toEntry (e : (Fin N × Message) × Option Signature) :
    (t : (SignSpec N).Domain) × (SignSpec N).Range t :=
  ⟨e.1, e.2⟩

/-- The states of the two games correspond, with room for `b` more hash calls in the game. -/
structure Related (qH : ℕ) (sk : Fin N → Seeded.SecretKey) (b : ℕ) (s₁ : ModelState N)
    (s₂ : GState N) : Prop where
  cache : s₁.2 = s₂.2
  over : s₂.1.over = false
  hashes : s₂.1.hashes + b ≤ qH
  signed : (s₂.1.signed.map toEntry).Sublist s₁.1
  replay : ∀ e ∈ s₁.1, ∀ c', s₁.2 ≤ c' →
    (simulateQ (impl D Rng) (simulateQ uHash
      (Seeded.sign (sk e.1.1) e.1.2 : OracleComp SchemeHashSpec _))).run c' =
        pure ((e.2 : Option Signature), c')

/-- The games start in states that correspond. -/
theorem related_init (qH : ℕ) (sk : Fin N → Seeded.SecretKey) (c : Eager.Cache D Rng) :
    Related qH sk qH ([], c) ({}, c) where
  cache := rfl
  over := rfl
  hashes := by simp
  signed := List.Sublist.slnil
  replay := fun e he => by simp at he

theorem Related.mono {qH b b' : ℕ} {sk : Fin N → Seeded.SecretKey} {s₁ : ModelState N}
    {s₂ : GState N} (h : Related qH sk b s₁ s₂) (hb : b' ≤ b) : Related qH sk b' s₁ s₂ :=
  { h with hashes := (Nat.add_le_add_left hb _).trans h.hashes }

/-- A query of the unified oracle only adds to its cache. -/
theorem le_of_mem_support_impl (t : UWorld.Domain) (c : Eager.Cache D Rng)
    (w : UWorld.Range t × Eager.Cache D Rng) (hw : w ∈ support ((impl D Rng t).run c)) :
    c ≤ w.2 := by
  refine le_of_mem_support_run (hs := D →ₒ Rng) (liftM (UWorld.query t)) c ?_
  rw [simulateQ_spec_query]
  exact hw

/-! ## A sample or a hash call -/

/-- The joint step of a query of the world: the model keeps its log, the game moves to `g'`, which
counts `k` more hash calls. -/
theorem world_step_aux (qH : ℕ) (sk : Fin N → Seeded.SecretKey) (b k : ℕ) {β : Type}
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk b s₁ s₂) (hk : k ≤ b)
    (g' : GameState N) (hsigned : g'.signed = s₂.1.signed) (hover : g'.over = s₂.1.over)
    (hhashes : g'.hashes = s₂.1.hashes + k)
    (X : ProbComp (β × Eager.Cache D Rng)) (hX : ∀ w ∈ support X, s₁.2 ≤ w.2) :
    ∃ J : ProbComp (β × ModelState N × GState N),
      (∀ f : β × ModelState N → ℝ≥0∞,
        expectedValue ((fun w => (w.1, (s₁.1, w.2))) <$> X) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : β × GState N → ℝ≥0∞,
        expectedValue ((fun w => (w.1, (g', w.2))) <$> X) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk (b - k) j.2.1 j.2.2 := by
  refine ⟨(fun w => (w.1, (s₁.1, w.2), (g', w.2))) <$> X, fun f => ?_, fun f => ?_, ?_⟩
  · simp only [expectedValue_map]
  · simp only [expectedValue_map]
  · intro j hj
    rw [support_map] at hj
    obtain ⟨w, hw, rfl⟩ := hj
    exact {
      cache := rfl
      over := hover.trans hR.over
      hashes := by
        have := hR.hashes
        dsimp only
        omega
      signed := hsigned ▸ hR.signed
      replay := fun e he c' hc' => hR.replay e he c' ((hX w hw).trans hc') }

/-! ## A signing request -/

/-- An answer of the game is recorded. -/
theorem mem_signed_of_answer {g : GameState N} {request : Fin N × Message}
    {answer : Option Signature} (h : g.answer request = some answer) :
    (request, answer) ∈ g.signed := by
  unfold GameState.answer at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  have h3 : e.1 = request := of_decide_eq_true h1
  rw [← h3]
  exact h2

/-- **A signing request, in the two games.** The public keys are those of the secret keys. -/
theorem sign_step (qH : ℕ) (pk : Fin N → PublicKey) (sk : Fin N → Seeded.SecretKey)
    (hkeys : ∀ u, pk u = pkOfSecret (sk u)) (b : ℕ) (request : Fin N × Message)
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk b s₁ s₂) :
    ∃ J : ProbComp (Option Signature × ModelState N × GState N),
      (∀ f : Option Signature × ModelState N → ℝ≥0∞,
        expectedValue (modelRunner.run (modelOracles sk (.inr request)) s₁) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : Option Signature × GState N → ℝ≥0∞,
        expectedValue ((gameRunner sk).run (gameOracles qH pk (.inr request)) s₂) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk b j.2.1 j.2.2 := by
  obtain ⟨log, c⟩ := s₁
  obtain ⟨g, c₂⟩ := s₂
  obtain rfl : c = c₂ := hR.cache
  obtain ⟨X, hX⟩ : ∃ X, X = (simulateQ (impl D Rng) (simulateQ uHash
      (Seeded.sign (sk request.1) request.2 : OracleComp SchemeHashSpec _))).run c := ⟨_, rfl⟩
  have hM : modelRunner.run (modelOracles sk (.inr request)) (log, c) =
      (fun w => (w.1, (log ++ [⟨request, w.1⟩], w.2))) <$> X := by
    rw [hX]
    exact modelRunner_run_sign sk request (log, c)
  rw [hM, gameRunner_run_sign]
  rcases ha : g.answer request with _ | answer
  · -- a new request
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (simulateQ (impl D Rng) (simulateQ (realImpl sk)
        (signVia (pk request.1) request.1 request.2))).run c := ⟨_, rfl⟩
    have hXY : X = (fun w => (w.1.map Prod.fst, w.2)) <$> Y := by
      rw [hX, hY, hkeys, ← simulateQ_realImpl_signVia sk request.1 request.2, simulateQ_map,
        StateT.run_map]
    refine ⟨(fun w => (w.1.map Prod.fst,
        (log ++ [⟨request, w.1.map Prod.fst⟩], w.2),
        ({ g with
            signed := g.signed ++ [(request, w.1.map Prod.fst)],
            opened := g.opened ++ (w.1.map fun x => (request.1, x.2)).toList }, w.2))) <$> Y,
      ?_, ?_, ?_⟩
    · intro f
      rw [hXY]
      simp only [Functor.map_map, expectedValue_map]
    · intro f
      dsimp only
      rw [← hY]
      simp only [expectedValue_map]
    · intro j hj
      rw [support_map] at hj
      obtain ⟨w, hw, rfl⟩ := hj
      have hmem : (w.1.map Prod.fst, w.2) ∈ support X := by
        rw [hXY, support_map]
        exact ⟨w, hw, rfl⟩
      rw [hX] at hmem
      obtain ⟨hle, hrep⟩ := run_uHash_replay _ c _ hmem
      exact {
        cache := rfl
        over := hR.over
        hashes := hR.hashes
        signed := by
          rw [List.map_append]
          exact hR.signed.append (List.Sublist.refl _)
        replay := by
          intro e he c' hc'
          rcases List.mem_append.mp he with he | he
          · exact hR.replay e he c' (hle.trans hc')
          · rw [List.mem_singleton] at he
            subst he
            exact hrep c' hc' }
  · -- a request that was answered before
    have hmemL : (⟨request, answer⟩ : (t : (SignSpec N).Domain) × (SignSpec N).Range t) ∈ log :=
      hR.signed.subset (List.mem_map_of_mem (f := toEntry) (mem_signed_of_answer ha))
    have hpure := hR.replay _ hmemL
    have hXc : X = pure (answer, c) := by
      rw [hX]
      exact hpure c le_rfl
    refine ⟨pure (answer, (log ++ [⟨request, answer⟩], c), (g, c)), ?_, ?_, ?_⟩
    · intro f
      rw [hXc]
      simp
    · intro f
      simp
    · intro j hj
      rw [support_pure, Set.mem_singleton_iff] at hj
      subst hj
      exact {
        cache := rfl
        over := hR.over
        hashes := hR.hashes
        signed := hR.signed.trans (List.sublist_append_left _ _)
        replay := by
          intro e he c' hc'
          rcases List.mem_append.mp he with he | he
          · exact hR.replay e he c' hc'
          · rw [List.mem_singleton] at he
            subst he
            exact hpure c' hc' }

/-! ## The adversary phase and the verification -/

/-- **A query of the adversary, in the two games.** The adversary's hash calls are counted by
`advHashCalls`; the budget `b` of the adversary is kept apart from `V` more hash calls. -/
theorem adversary_step (qH V : ℕ) (pk : Fin N → PublicKey) (sk : Fin N → Seeded.SecretKey)
    (hkeys : ∀ u, pk u = pkOfSecret (sk u)) (t : (ASpec N).Domain) (b : ℕ)
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk (b + V) s₁ s₂)
    (hb : advHashCalls t ≤ b) :
    ∃ J : ProbComp ((ASpec N).Range t × ModelState N × GState N),
      (∀ f : (ASpec N).Range t × ModelState N → ℝ≥0∞,
        expectedValue (modelRunner.run (modelOracles sk t) s₁) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : (ASpec N).Range t × GState N → ℝ≥0∞,
        expectedValue ((gameRunner sk).run (gameOracles qH pk t) s₂) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk (b - advHashCalls t + V) j.2.1 j.2.2 := by
  rcases t with t | request
  · have hX : ∀ w ∈ support ((simulateQ (impl D Rng) (splitImpl t)).run s₁.2), s₁.2 ≤ w.2 :=
      fun w hw => le_of_mem_support_run (hs := D →ₒ Rng) _ _ hw
    rcases t with n | x
    · obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk (b + V) 0 hR (Nat.zero_le _) s₂.1 rfl rfl
        rfl _ hX
      refine ⟨J, fun f => ?_, fun f => ?_, fun j hj => (hJR j hj).mono (by simp [advHashCalls])⟩
      · rw [modelRunner_run_world]
        exact hJ₁ f
      · rw [gameRunner_run_sample, ← hR.cache]
        exact hJ₂ f
    · have hcost : advHashCalls (Sum.inl (Sum.inr x) : (ASpec N).Domain) = 1 := rfl
      rw [hcost] at hb ⊢
      have hlt : s₂.1.hashes < qH := by
        have := hR.hashes
        omega
      obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk (b + V) 1 hR (by omega)
        { s₂.1 with hashes := s₂.1.hashes + 1 } rfl rfl rfl _ hX
      refine ⟨J, fun f => ?_, fun f => ?_, fun j hj => (hJR j hj).mono (by omega)⟩
      · rw [modelRunner_run_world]
        exact hJ₁ f
      · rw [gameRunner_run_hash sk qH pk x s₂ hlt, ← hR.cache]
        exact hJ₂ f
  · obtain ⟨J, hJ₁, hJ₂, hJR⟩ := sign_step qH pk sk hkeys (b + V) request hR
    exact ⟨J, hJ₁, hJ₂, fun j hj => (hJR j hj).mono (by simp [advHashCalls])⟩

/-- **A query of the verification, in the two games.** Its hash calls are counted by
`hashCost`. -/
theorem verify_step (qH : ℕ) (sk : Fin N → Seeded.SecretKey) (t : UWorld.Domain) (b : ℕ)
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk b s₁ s₂)
    (hb : hashCost D Rng t ≤ b) :
    ∃ J : ProbComp (UWorld.Range t × ModelState N × GState N),
      (∀ f : UWorld.Range t × ModelState N → ℝ≥0∞,
        expectedValue (verifyRunner.run (QueryImpl.id' UWorld t) s₁) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : UWorld.Range t × GState N → ℝ≥0∞,
        expectedValue ((gameRunner sk).run (worldHandler (N := N) qH t) s₂) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk (b - hashCost D Rng t) j.2.1 j.2.2 := by
  have hX : ∀ w ∈ support ((impl D Rng t).run s₁.2), s₁.2 ≤ w.2 :=
    fun w hw => le_of_mem_support_impl t _ w hw
  rcases t with n | x
  · obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk b 0 hR (Nat.zero_le _) s₂.1 rfl rfl
      rfl _ hX
    refine ⟨J, fun f => ?_, fun f => ?_, hJR⟩
    · rw [verifyRunner_run]
      exact hJ₁ f
    · rw [gameRunner_run_worldHandler_inl, ← hR.cache]
      exact hJ₂ f
  · have hcost : hashCost D Rng (.inr x) = 1 := rfl
    rw [hcost] at hb ⊢
    have hlt : s₂.1.hashes < qH := by
      have := hR.hashes
      omega
    obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk b 1 hR hb
      { s₂.1 with hashes := s₂.1.hashes + 1 } rfl rfl rfl _ hX
    refine ⟨J, fun f => ?_, fun f => ?_, hJR⟩
    · rw [verifyRunner_run]
      exact hJ₁ f
    · rw [gameRunner_run_worldHandler_inr sk qH x s₂ hlt, ← hR.cache]
      exact hJ₂ f

end leanSphincs.MultiUser.Core

end
