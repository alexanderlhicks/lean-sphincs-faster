module

public import Proof.MultiUser.Reduction.CoverGame
public import Proof.MultiUser.Infrastructure.Guarded

@[expose] public section

/-!
# A signature of the game, stage by stage, against a simulator

The game runs against a simulator `impl` of the unified oracle and of the two queries to the keys,
with states `σ`. This file collects what the potential of the covered digests needs to know about
such runs.

* A signature of the game is the base randomizer `R0` of its request (`askWalk`), then the scan of
  the candidates `R0, R0 + 1, …` for one whose digest index lands, and the digest and the tail at the
  candidate found (`signFrom`, `signEnd`; `signVia_eq`). The scan makes one digest call per
  candidate (`run_signFrom_succ`); the digest repeats the call of the candidate found
  (`messageDigest_eq_map`).
* Under `Laws`, a signature of request `(u, m)` changes the log only at the digest inputs of the
  points `(u, m, R)`, the dead instances only grow, and the index of the signature lands
  (`frame_of_mem_signVia`, `log_of_mem_signVia`); so the game keeps `OpenedLanded`.
* The queries of the adversary and of the verification are steps of one handler on the state of
  the game and of the simulator (`coverStack`, `coverWorld`, `expectedValue_play`); a potential
  that no step raises, from the states of an invariant, bounds the game
  (`expectedValue_play_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params] {N : ℕ} {σ : Type}

/-! ## The state of the game after a signing request -/

/-- The state of the game after the answer `found` to a new signing request. -/
def GameState.after (g : GameState N) (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) : GameState N :=
  { g with
    signed := g.signed ++ [(request, found.map Prod.fst)]
    opened := g.opened ++ (found.map fun s => (request.1, s.2)).toList }

theorem GameState.answer_after (g : GameState N) (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) (req : Fin N × Message) :
    (g.after request found).answer req =
      (g.answer req).or (if request = req then some (found.map Prod.fst) else none) := by
  unfold GameState.answer GameState.after
  dsimp only
  rw [List.find?_append]
  cases hfind : g.signed.find? fun entry => decide (entry.1 = req) with
  | some e => simp
  | none =>
    by_cases h : request = req
    · simp [h]
    · simp [h]

theorem GameState.isSome_answer_after_self (g : GameState N) (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) :
    ((g.after request found).answer request).isSome = true := by
  rw [GameState.answer_after, ite_eq_left rfl]
  cases g.answer request <;> rfl

theorem GameState.answer_after_eq_none {g : GameState N} {request : Fin N × Message}
    {found : Option (Signature × Index × Sel)} {req : Fin N × Message}
    (h : (g.after request found).answer req = none) : request ≠ req ∧ g.answer req = none := by
  rw [GameState.answer_after] at h
  cases hg : g.answer req with
  | some a =>
    rw [hg] at h
    exact absurd h (by simp)
  | none =>
    refine ⟨fun heq => ?_, rfl⟩
    rw [hg, ite_eq_left heq] at h
    exact absurd h (by simp)

theorem GameState.requests_after (g : GameState N) (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) (v : Fin N) :
    (g.after request found).requests v = g.requests v + if request.1 = v then 1 else 0 := by
  unfold GameState.requests GameState.after
  dsimp only
  rw [List.countP_append]
  by_cases h : request.1 = v <;> simp [h]

theorem GameState.requests_le_after (g : GameState N) (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) (v : Fin N) :
    g.requests v ≤ (g.after request found).requests v := by
  rw [GameState.requests_after]
  exact Nat.le_add_right _ _

theorem GameState.requests_after_ne (g : GameState N) {request : Fin N × Message}
    (found : Option (Signature × Index × Sel)) {v : Fin N} (hv : request.1 ≠ v) :
    (g.after request found).requests v = g.requests v := by
  rw [GameState.requests_after, ite_eq_right hv, Nat.add_zero]

/-- What the game excludes, it excludes after a signing request. -/
theorem Excl.after {r : ℕ} {g : GameState N} {π : Pt N} (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) (h : Excl r g π) :
    Excl r (g.after request found) π := by
  rcases h with ⟨e, he, rest⟩ | h
  · exact Or.inl ⟨e, List.mem_append_left _ he, rest⟩
  · exact Or.inr (lt_of_lt_of_le h (g.requests_le_after request found π.1))

/-- Every index that the game opened lies in the kept subtree. -/
def OpenedLanded (g : GameState N) : Prop :=
  ∀ e ∈ g.opened, Landed e.2.1

/-- A signing request keeps the opened indices in the kept subtree when its signature lands. -/
theorem OpenedLanded.after {g : GameState N} (h : OpenedLanded g) (request : Fin N × Message)
    {found : Option (Signature × Index × Sel)} (hf : ∀ s ∈ found, Landed s.2.1) :
    OpenedLanded (g.after request found) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · cases found with
    | none => exact absurd he (by simp)
    | some s =>
      have he' : e = (request.1, s.2) := List.mem_singleton.mp he
      rw [he']
      exact hf s rfl

/-! ## The stages of a signature -/

theorem liftWorld_pure {α : Type} (a : α) :
    liftWorld (N := N) (pure a : OracleComp UWorld α) = pure a := by
  unfold liftWorld
  exact simulateQ_pure _ _

theorem liftWorld_bind {α β : Type} (x : OracleComp UWorld α) (f : α → OracleComp UWorld β) :
    liftWorld (N := N) (x >>= f) = liftWorld x >>= fun a => liftWorld (f a) := by
  unfold liftWorld
  exact simulateQ_bind _ _ _

theorem liftWorld_map {α β : Type} (f : α → β) (x : OracleComp UWorld α) :
    liftWorld (N := N) (f <$> x) = f <$> liftWorld x := by
  unfold liftWorld
  exact simulateQ_map _ _ _

/-- The digest call of a candidate, in the game. -/
def digestCallG (pk₀ : PublicKey) (m : Message) (R : Randomness) :
    OracleComp (GameSpec N) HashOutput :=
  liftWorld (simulateQ uHash
    (messageDigestCall pk₀.parameter pk₀.root m R : OracleComp SchemeHashSpec _))

/-- The digest of a candidate, in the game. -/
def digestG (pk₀ : PublicKey) (m : Message) (R : Randomness) :
    OracleComp (GameSpec N) MessageDigest :=
  liftWorld (simulateQ uHash
    (messageDigest pk₀.parameter pk₀.root m R : OracleComp SchemeHashSpec _))

/-- The end of a signature with a candidate: the digest and the tail. -/
def signEnd (pk₀ : PublicKey) (u : Fin N) (m : Message) (R : Randomness) :
    OracleComp (GameSpec N) (Option (Signature × Index × Sel)) := do
  let digest ← digestG pk₀ m R
  let tail ← askTail u (digestIndex digest) (digestLeaves digest)
  return tail.map fun t => (⟨R, t.1, t.2⟩, digestIndex digest, digestLeaves digest)

/-- A signature from the scan for a candidate on: the candidates one by one, `R, R + 1, …`. -/
def signFrom (pk₀ : PublicKey) (u : Fin N) (m : Message) :
    ℕ → Randomness → OracleComp (GameSpec N) (Option (Signature × Index × Sel))
  | 0, _ => pure none
  | n + 1, R => digestCallG pk₀ m R >>= fun first =>
      if Landed (blockIndex first) then signEnd pk₀ u m R else signFrom pk₀ u m n (R + 1)

/-- The end of a signature after the scan. -/
def signCont (pk₀ : PublicKey) (u : Fin N) (m : Message) :
    Option (Randomness × Index) → OracleComp (GameSpec N) (Option (Signature × Index × Sel))
  | none => pure none
  | some (R, _) => signEnd pk₀ u m R

theorem signFrom_eq (pk₀ : PublicKey) (u : Fin N) (m : Message) :
    ∀ (n : ℕ) (R : Randomness),
      liftWorld (simulateQ uHash (Seeded.signDigestLoop (SecretKey.ofPublic pk₀) m n R :
          OracleComp SchemeHashSpec _)) >>= signCont pk₀ u m =
        signFrom pk₀ u m n R
  | 0, _ => by
    rw [Seeded.signDigestLoop, simulateQ_pure, liftWorld_pure, pure_bind]
    rfl
  | n + 1, R => by
    rw [Seeded.signDigestLoop, Seeded.signAttempt, signFrom]
    simp only [simulateQ_bind, liftWorld_bind, bind_assoc]
    refine bind_congr fun first => ?_
    by_cases h : Landed (blockIndex first)
    · simp only [ite_eq_left h, simulateQ_pure, liftWorld_pure, pure_bind]
      rfl
    · simp only [ite_eq_right h, simulateQ_pure, liftWorld_pure, pure_bind]
      exact signFrom_eq pk₀ u m n (R + 1)

/-- **A signature of the game, stage by stage**: the base randomizer, then the scan. -/
theorem signVia_eq (pk₀ : PublicKey) (u : Fin N) (m : Message) :
    signVia pk₀ u m = askWalk u m >>= signFrom pk₀ u m digestAttemptLimit := by
  unfold signVia
  refine bind_congr fun base => ?_
  rw [← signFrom_eq]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨R, idx⟩ <;> rfl

omit [Params] in
theorem sequenceFin_one {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (c : m α) :
    ∀ (n : ℕ), n = 1 → sequenceFin (n := n) (fun _ => c) = (fun y => fun _ => y) <$> c
  | _, rfl => by
    change (do
      let head ← c
      let tail ← (pure Fin.elim0 : m (Fin 0 → α))
      return (Fin.cases head tail : Fin 1 → α)) = _
    simp only [pure_bind]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun y => ?_
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl

/-- **The digest is the cut of its one call.** -/
theorem messageDigest_eq_map {m : Type → Type} [Monad m] [LawfulMonad m] [HasQuery HashSpec m]
    (P : PublicParameter) (root : Digest) (message : Message) (R : Randomness) :
    messageDigest (m := m) P root message R =
      (fun y => digestOfAnswer y) <$> messageDigestCall P root message R := by
  unfold messageDigest
  rw [sequenceFin_one _ digestCalls Security.digestCalls_eq_one, bind_map_left,
    map_eq_bind_pure_comp]
  rfl

variable (impl : QueryImpl (GameSpec N) (StateT σ ProbComp))

theorem simulateQ_digestCallG (pk₀ : PublicKey) (m : Message) (R : Randomness) :
    simulateQ impl (digestCallG pk₀ m R) =
      (fun y : Rng => y.1) <$>
        impl (.inl (.inr (.inl (messageDigestInput pk₀.parameter pk₀.root m R)))) := by
  unfold digestCallG
  rw [simulateQ_liftWorld]
  rfl

theorem simulateQ_digestG (pk₀ : PublicKey) (m : Message) (R : Randomness) :
    simulateQ impl (digestG pk₀ m R) =
      (fun y : Rng => digestOfAnswer y.1) <$>
        impl (.inl (.inr (.inl (messageDigestInput pk₀.parameter pk₀.root m R)))) := by
  unfold digestG
  rw [messageDigest_eq_map, simulateQ_map, liftWorld_map, simulateQ_map]
  change _ <$> simulateQ impl (digestCallG pk₀ m R) = _
  rw [simulateQ_digestCallG, Functor.map_map]

theorem simulateQ_askWalk (u : Fin N) (m : Message) :
    simulateQ impl (askWalk u m) = impl (.inr (.inl (u, m))) :=
  simulateQ_spec_query _ _

theorem simulateQ_askTail (u : Fin N) (i : Index) (sel : Sel) :
    simulateQ impl (askTail u i sel) = impl (.inr (.inr (u, i, sel))) :=
  simulateQ_spec_query _ _

/-- A signature under the simulator: the base randomizer, then the scan. -/
theorem run_signVia (pk₀ : PublicKey) (u : Fin N) (m : Message) (z : σ) :
    (simulateQ impl (signVia pk₀ u m)).run z =
      (impl (.inr (.inl (u, m)))).run z >>= fun w =>
        (simulateQ impl (signFrom pk₀ u m digestAttemptLimit w.1)).run w.2 := by
  rw [signVia_eq, simulateQ_bind, StateT.run_bind, simulateQ_askWalk]
  rfl

/-- A candidate of the scan under the simulator: its digest call, then the end of the signature
when its index lands, and the next candidate otherwise. -/
theorem run_signFrom_succ (pk₀ : PublicKey) (u : Fin N) (m : Message) (n : ℕ) (R : Randomness)
    (z : σ) :
    (simulateQ impl (signFrom pk₀ u m (n + 1) R)).run z =
      (impl (.inl (.inr (.inl (messageDigestInput pk₀.parameter pk₀.root m R))))).run z >>=
        fun w => if Landed (blockIndex w.1.1) then (simulateQ impl (signEnd pk₀ u m R)).run w.2
          else (simulateQ impl (signFrom pk₀ u m n (R + 1))).run w.2 := by
  rw [signFrom, simulateQ_bind, StateT.run_bind, simulateQ_digestCallG, StateT.run_map,
    bind_map_left]
  refine bind_congr fun w => ?_
  split_ifs <;> rfl

theorem run_signFrom_zero (pk₀ : PublicKey) (u : Fin N) (m : Message) (R : Randomness) (z : σ) :
    (simulateQ impl (signFrom pk₀ u m 0 R)).run z = pure (none, z) := by
  rw [signFrom, simulateQ_pure, StateT.run_pure]

/-- The end of a signature under the simulator: the digest call, then the tail at the index and
the selection of the digest of its answer. -/
theorem run_signEnd (pk₀ : PublicKey) (u : Fin N) (m : Message) (R : Randomness) (z : σ) :
    (simulateQ impl (signEnd pk₀ u m R)).run z =
      (impl (.inl (.inr (.inl (messageDigestInput pk₀.parameter pk₀.root m R))))).run z >>=
        fun w => (fun v : Tail × σ => (v.1.map fun t =>
            ((⟨R, t.1, t.2⟩ : Signature), blockIndex w.1.1, digestLeaves (digestOfAnswer w.1.1)),
            v.2)) <$>
          (impl (.inr (.inr (u, blockIndex w.1.1, digestLeaves (digestOfAnswer w.1.1))))).run
            w.2 := by
  unfold signEnd
  rw [simulateQ_bind, StateT.run_bind, simulateQ_digestG, StateT.run_map, bind_map_left]
  refine bind_congr fun w => ?_
  dsimp only
  rw [digestIndex_digestOfAnswer, simulateQ_bind, StateT.run_bind, simulateQ_askTail]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp]

/-! ## What a signature changes, under the laws of the simulator -/

variable {impl} {V : SimView N σ} {J : GameState N → σ → Prop} {pk : Fin N → PublicKey}

/-- The end of a signature whose candidate's digest call was answered with `y`: the tail at the
index and the selection of the digest of `y`. -/
theorem run_signEnd_of_logged (hL : Laws V impl pk J) {g : GameState N} {s : σ} (hJ : J g s)
    {u : Fin N} {m : Message} {R : Randomness} {y : Rng}
    (hlog : V.log s (dIn pk (u, m, R)) = some y) :
    (simulateQ impl (signEnd (pk u) u m R)).run s =
      (fun v : Tail × σ => (v.1.map fun t =>
          ((⟨R, t.1, t.2⟩ : Signature), blockIndex y.1, digestLeaves (digestOfAnswer y.1)), v.2)) <$>
        (impl (.inr (.inr (u, blockIndex y.1, digestLeaves (digestOfAnswer y.1))))).run s := by
  have h := hL.hash_logged g s (dIn pk (u, m, R)) y hJ hlog
  unfold dIn at h
  rw [run_signEnd]
  erw [h, pure_bind]

/-- **What the scan of a request changes**: the log only at the digest inputs of the points of the
request, the dead instances only grow, and the index of a signature lands. -/
theorem frame_of_mem_signFrom (hL : Laws V impl pk J) (g : GameState N) (u : Fin N)
    (m : Message) : ∀ (n : ℕ) (R : Randomness) (s : σ), J g s →
      ∀ w ∈ support ((simulateQ impl (signFrom (pk u) u m n R)).run s),
        (∀ x, (∀ R', x ≠ dIn pk (u, m, R')) → V.log w.2 x = V.log s x) ∧ V.DeadLE s w.2 ∧
          ∀ found ∈ w.1, Landed found.2.1
  | 0, R, s, _, w, hw => by
    rw [run_signFrom_zero, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨fun _ _ => rfl, SimView.DeadLE.refl V s, fun _ h => by simp at h⟩
  | n + 1, R, s, hJ, w, hw => by
    rw [run_signFrom_succ, mem_support_bind_iff] at hw
    obtain ⟨w1, hw1, hw⟩ := hw
    obtain ⟨hJ1, hlog1, hframe1, hdead1⟩ := hL.hash_mem g s (dIn pk (u, m, R)) w1 hJ hw1
    split_ifs at hw with hl
    · rw [run_signEnd_of_logged hL hJ1 hlog1, support_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      obtain ⟨hlogv, hdeadv, -⟩ := hL.tail_mem g w1.2 u _ _ v hJ1 hv
      refine ⟨fun x hx => ?_, hdead1.trans hdeadv, fun found hf => ?_⟩
      · dsimp only
        rw [hlogv, hframe1 x (hx R)]
      · dsimp only at hf
        simp only [Option.mem_def, Option.map_eq_some_iff] at hf
        obtain ⟨t, -, rfl⟩ := hf
        exact hl
    · obtain ⟨hframe2, hdead2, hland2⟩ := frame_of_mem_signFrom hL g u m n (R + 1) w1.2 hJ1 w hw
      refine ⟨fun x hx => ?_, hdead1.trans hdead2, hland2⟩
      rw [hframe2 x hx, hframe1 x (hx R)]

/-- **What a signature changes**: the log only at the digest inputs of the points of its request,
the dead instances only grow, and the index of the signature lands. -/
theorem frame_of_mem_signVia (hL : Laws V impl pk J) {g : GameState N} {s : σ} (hJ : J g s)
    {u : Fin N} {m : Message} {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signVia (pk u) u m)).run s)) :
    (∀ x, (∀ R', x ≠ dIn pk (u, m, R')) → V.log w.2 x = V.log s x) ∧ V.DeadLE s w.2 ∧
      ∀ found ∈ w.1, Landed found.2.1 := by
  rw [run_signVia, mem_support_bind_iff] at hw
  obtain ⟨w1, hw1, hw⟩ := hw
  obtain ⟨hJ1, hlog1, hdead1⟩ := hL.walk_mem g s u m w1 hJ hw1
  obtain ⟨hframe2, hdead2, hland2⟩ :=
    frame_of_mem_signFrom hL g u m digestAttemptLimit w1.1 w1.2 hJ1 w hw
  refine ⟨fun x hx => ?_, hdead1.trans hdead2, hland2⟩
  rw [hframe2 x hx, hlog1]

/-- **A signature asks the unified oracle for the digest calls of its request only.** -/
theorem log_of_mem_signVia (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    {g : GameState N} {s : σ} (hJ : J g s) {u : Fin N} {m : Message}
    {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signVia (pk u) u m)).run s)) {π : Pt N}
    (hπ : (π.1, π.2.1) ≠ (u, m)) : V.log w.2 (dIn pk π) = V.log s (dIn pk π) :=
  (frame_of_mem_signVia hL hJ hw).1 _ fun R heq => hπ (by
    have h := dIn_injective hpk heq
    rw [h])

/-! ## The game, step by step -/

variable (impl)

/-- The queries of the adversary, answered by the game against the simulator: a handler on the
state of the game and of the simulator. -/
noncomputable def coverStack (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (UWorld + SignSpec N) (StateT (GameState N × σ) ProbComp) :=
  stack (worldHandler (N := N) qH + signHandler pk) impl

/-- The hash calls of the verification, answered in the same way. -/
noncomputable def coverWorld (qH : ℕ) : QueryImpl UWorld (StateT (GameState N × σ) ProbComp) :=
  stack (worldHandler (N := N) qH) impl

theorem coverStack_world (qH : ℕ) (pk : Fin N → PublicKey) (t : UWorld.Domain) :
    coverStack impl qH pk (.inl t) = coverWorld impl qH t := rfl

/-- A sample of the adversary or of the verification. -/
theorem coverWorld_sample_run (qH n : ℕ) (g : GameState N) (z : σ) :
    (coverWorld impl qH (.inl n)).run (g, z) =
      (fun w : Fin (n + 1) × σ => (w.1, (g, w.2))) <$> (impl (.inl (.inl n))).run z := by
  change (fun a : (Fin (n + 1) × GameState N) × σ => (a.1.1, (a.1.2, a.2))) <$>
      (simulateQ impl
        ((liftM ((GameSpec N).query (.inl (.inl n))) : OracleComp (GameSpec N) _) >>=
          fun a => pure (a, g))).run z = _
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- A hash call of the adversary or of the verification: within the budget, a hash call of the
simulator. -/
theorem coverWorld_hash_run (qH : ℕ) (x : D) (g : GameState N) (z : σ) :
    (coverWorld impl qH (.inr x)).run (g, z) =
      if g.hashes < qH then
        (fun w : Rng × σ => (w.1, (({ g with hashes := g.hashes + 1 } : GameState N), w.2))) <$>
          (impl (.inl (.inr x))).run z
      else pure (default, (({ g with over := true } : GameState N), z)) := by
  change (fun a : (Rng × GameState N) × σ => (a.1.1, (a.1.2, a.2))) <$>
      (simulateQ impl
        (if g.hashes < qH then
          (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
            (liftM ((GameSpec N).query (.inl (.inr x))) : OracleComp (GameSpec N) Rng)
        else pure (default, { g with over := true }))).run z = _
  by_cases hlt : g.hashes < qH
  · rw [ite_eq_left hlt, ite_eq_left hlt, simulateQ_map, simulateQ_spec_query, StateT.run_map,
      Functor.map_map]
  · rw [ite_eq_right hlt, ite_eq_right hlt, simulateQ_pure, StateT.run_pure, map_pure]

/-- A signing request: answered before, the same answer; otherwise a signature through the two
queries to the key. -/
theorem coverStack_sign_run (qH : ℕ) (pk : Fin N → PublicKey) (request : Fin N × Message)
    (g : GameState N) (z : σ) :
    (coverStack impl qH pk (.inr request)).run (g, z) =
      match g.answer request with
      | some answer => pure (answer, (g, z))
      | none =>
        (fun w : Option (Signature × Index × Sel) × σ =>
            (w.1.map Prod.fst, (g.after request w.1, w.2))) <$>
          (simulateQ impl (signVia (pk request.1) request.1 request.2)).run z := by
  change (fun a : (Option Signature × GameState N) × σ => (a.1.1, (a.1.2, a.2))) <$>
      (simulateQ impl
      (match g.answer request with
      | some answer => pure (answer, g)
      | none =>
        (fun found => (found.map Prod.fst, { g with
            signed := g.signed ++ [(request, found.map Prod.fst)],
            opened := g.opened ++ (found.map fun s => (request.1, s.2)).toList })) <$>
          signVia (pk request.1) request.1 request.2)).run z = _
  cases hans : g.answer request with
  | some answer =>
    dsimp only
    rw [simulateQ_pure, StateT.run_pure, map_pure]
  | none =>
    dsimp only
    rw [simulateQ_map, StateT.run_map, Functor.map_map]
    rfl

/-- **The game, step by step**: the run of the adversary, then the verification of its forgery. -/
theorem expectedValue_play (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) (z : σ)
    (f : Outcome N × σ → ℝ≥0∞) :
    expectedValue ((simulateQ impl (play qH A pk)).run z) f =
      expectedValue ((simulateQ (coverStack impl qH pk) (A pk)).run ({}, z))
        fun a => expectedValue ((simulateQ (coverWorld impl qH)
            (simulateQ uHash (verifyProg (pk a.1.1) a.1.2))).run a.2)
          fun b => f (((a.1, b.1), b.2.1), b.2.2) := by
  unfold play
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, expectedValue_bind]
  unfold coverStack
  rw [simulateQ_stack, expectedValue_map]
  refine congrArg (expectedValue _) (funext fun a => ?_)
  dsimp only
  rw [StateT.run_bind]
  simp only [StateT.run_pure, bind_pure_comp]
  unfold coverWorld
  rw [simulateQ_map, StateT.run_map, simulateQ_stack, Functor.map_map, expectedValue_map]

/-- **A potential bounds the game**: a potential that no query of the adversary raises in
expectation, from the states of an invariant that the queries of the adversary and of the
verification keep, bounds what the game returns where it bounds the end. -/
theorem expectedValue_play_le (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey)
    (Inv : GameState N × σ → Prop) (hinv : QueryImpl.PreservesInv (coverStack impl qH pk) Inv)
    (hinvW : QueryImpl.PreservesInv (coverWorld impl qH) Inv) (Φ : GameState N × σ → ℝ≥0∞)
    (hstep : ∀ t s, Inv s →
      expectedValue ((coverStack impl qH pk t).run s) (fun w => Φ w.2) ≤ Φ s)
    {z : σ} (hz : Inv ({}, z)) (f : Outcome N × σ → ℝ≥0∞)
    (hf : ∀ (forgery : (Fin N × SignedMessage) × Bool) (s : GameState N × σ), Inv s →
      f ((forgery, s.1), s.2) ≤ Φ s) :
    expectedValue ((simulateQ impl (play qH A pk)).run z) f ≤ Φ ({}, z) := by
  rw [expectedValue_play]
  refine expectedValue_simulateQ_le_of_inv' (coverStack impl qH pk) Inv hinv Φ hstep (A pk)
    ({}, z) hz _ fun a ha => ?_
  exact expectedValue_simulateQ_le_of_inv' (coverWorld impl qH) Inv hinvW Φ
    (fun t s hs => hstep (.inl t) s hs) _ a.2 ha _ fun b hb => hf (a.1, b.1) b.2 hb

end leanSphincs.MultiUser.Core

end
