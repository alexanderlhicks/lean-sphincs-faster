module

public import Proof.MultiUser.Infrastructure.Average
public import Proof.MultiUser.Cover.Covered

@[expose] public section

/-!
# The cover potential for `N` users

The state of the cover game: the digests of the signatures of every user, the digests the
adversary tried against a user, and the number of tries it has left. A signature digest is a fresh
uniform element of `SigD` (for a key of leanSphincs: a kept instance and a selection), placed among
all digests `D` by `embed`; a try is a fresh uniform element of `D`.

The potential averages over a tape that completes the signatures of every user to `r`: the
probability that some try is covered at the end, plus, for every try left, the expectation of the
largest covered fraction of a user at the end. A signature leaves it unchanged, a try does not
increase it, it is at least 1 once a try is covered, and it starts at `q · E[max_u Y_u]`.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

variable {N r : ℕ} {SigD D : Type} [Fintype SigD] [Fintype D]

open Classical in
/-- The fraction of all digests that the signatures cover. -/
noncomputable def fraction (covered : List D → D → Prop) (signatures : List D) : ℝ≥0∞ :=
  (Finset.univ.filter fun digest => covered signatures digest).card / Fintype.card D

/-- The state of the cover game. -/
structure State (N : ℕ) (SigD D : Type) where
  /-- The signature digests of every user, in order. -/
  signed : Fin N → List SigD
  /-- The digests tried against a user. -/
  attempts : List (Fin N × D)
  /-- The tries left. -/
  budget : ℕ

/-- A further signature of user `u`. -/
def State.sign [DecidableEq (Fin N)] (s : State N SigD D) (u : Fin N) (digest : SigD) :
    State N SigD D :=
  { s with signed := Function.update s.signed u (s.signed u ++ [digest]) }

/-- A further try against user `u`. -/
def State.attempt (s : State N SigD D) (u : Fin N) (digest : D) : State N SigD D :=
  { s with attempts := s.attempts ++ [(u, digest)], budget := s.budget - 1 }

/-- The signature digests of user `u` once it has signed `r` times: those it has signed, then the
tape from there on. -/
def final (embed : Fin N → SigD → D) (signed : Fin N → List SigD) (tape : Fin N × Fin r → SigD)
    (u : Fin N) : List D :=
  (signed u ++ (List.ofFn fun n : Fin r => tape (u, n)).drop (signed u).length).map (embed u)

open Classical in
/-- Some try is covered by the final signatures of its user. -/
noncomputable def hitIndicator (covered : List D → D → Prop) (attempts : List (Fin N × D))
    (signatures : Fin N → List D) : ℝ≥0∞ :=
  if ∃ a ∈ attempts, covered (signatures a.1) a.2 then 1 else 0

/-- The largest covered fraction of a user. -/
noncomputable def maxFraction (covered : List D → D → Prop) (signatures : Fin N → List D) :
    ℝ≥0∞ :=
  ⨆ u, fraction covered (signatures u)

/-- The cover potential. -/
noncomputable def potential (covered : List D → D → Prop) (embed : Fin N → SigD → D) (r : ℕ)
    (s : State N SigD D) : ℝ≥0∞ :=
  average (fun tape : Fin N × Fin r → SigD =>
      hitIndicator covered s.attempts (final embed s.signed tape)) +
    s.budget * average (fun tape : Fin N × Fin r → SigD =>
      maxFraction covered (final embed s.signed tape))

variable (covered : List D → D → Prop) (embed : Fin N → SigD → D)

omit [Fintype SigD] [Fintype D] in
/-- Signing with a digest is reading it from the tape. -/
theorem final_sign (signed : Fin N → List SigD) (u : Fin N) (h : (signed u).length < r)
    (tape : Fin N × Fin r → SigD) (digest : SigD) :
    final embed (Function.update signed u (signed u ++ [digest])) tape =
      final embed signed (Function.update tape (u, ⟨(signed u).length, h⟩) digest) := by
  funext v
  by_cases hv : v = u
  · subst hv
    have hlen : (signed v).length <
        (List.ofFn fun n : Fin r =>
          Function.update tape (v, ⟨(signed v).length, h⟩) digest (v, n)).length := by
      simpa using h
    simp only [final, Function.update_self, List.length_append, List.length_singleton]
    congr 1
    rw [List.drop_eq_getElem_cons hlen, List.append_assoc, List.singleton_append]
    congr 2
    · simp
    · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.getElem_drop, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro heq
      have := congrArg (fun p : Fin N × Fin r => p.2.val) heq
      simp at this
      omega
  · have hne : ∀ n : Fin r, (v, n) ≠ (u, ⟨(signed u).length, h⟩) := fun n heq =>
      hv (congrArg Prod.fst heq)
    simp [final, Function.update_of_ne hv, Function.update_of_ne (hne _)]

/-- A signature leaves the potential unchanged on average. -/
theorem average_potential_sign [Nonempty SigD] (s : State N SigD D) (u : Fin N)
    (h : (s.signed u).length < r) :
    average (fun digest => potential covered embed r (s.sign u digest)) =
      potential covered embed r s := by
  simp only [potential, State.sign, final_sign embed s.signed u h]
  rw [average_add, average_const_mul,
    average_average_update (u, ⟨(s.signed u).length, h⟩)
      (fun tape => hitIndicator covered s.attempts (final embed s.signed tape)),
    average_average_update (u, ⟨(s.signed u).length, h⟩)
      (fun tape => maxFraction covered (final embed s.signed tape))]

omit [Fintype D] in
theorem hitIndicator_append_le (attempts : List (Fin N × D)) (u : Fin N) (digest : D)
    (signatures : Fin N → List D) :
    hitIndicator covered (attempts ++ [(u, digest)]) signatures ≤
      hitIndicator covered attempts signatures +
        (open Classical in if covered (signatures u) digest then 1 else 0) := by
  classical
  unfold hitIndicator
  by_cases h₁ : ∃ a ∈ attempts, covered (signatures a.1) a.2
  · have : ∃ a ∈ attempts ++ [(u, digest)], covered (signatures a.1) a.2 := by
      obtain ⟨a, ha, hc⟩ := h₁
      exact ⟨a, List.mem_append_left _ ha, hc⟩
    simp [h₁]
  · by_cases h₂ : covered (signatures u) digest
    · simp only [h₁, h₂, ite_true, ite_false, zero_add]
      split_ifs <;> simp
    · have : ¬ ∃ a ∈ attempts ++ [(u, digest)], covered (signatures a.1) a.2 := by
        rintro ⟨a, ha, hc⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact h₁ ⟨a, ha, hc⟩
        · rw [List.mem_singleton] at ha
          subst ha
          exact h₂ hc
      simp [h₁, h₂]

/-- A try does not increase the potential on average. -/
theorem average_potential_attempt_le (s : State N SigD D) (u : Fin N) (h : 0 < s.budget) :
    average (fun digest => potential covered embed r (s.attempt u digest)) ≤
      potential covered embed r s := by
  classical
  set hit := average (fun tape : Fin N × Fin r → SigD =>
    hitIndicator covered s.attempts (final embed s.signed tape)) with hhit
  set top := average (fun tape : Fin N × Fin r → SigD =>
    maxFraction covered (final embed s.signed tape)) with htop
  have hstep : ∀ digest : D, potential covered embed r (s.attempt u digest) ≤
      hit + average (fun tape : Fin N × Fin r → SigD =>
        if covered (final embed s.signed tape u) digest then (1 : ℝ≥0∞) else 0) +
        (s.budget - 1 : ℕ) * top := by
    intro digest
    simp only [potential, State.attempt]
    gcongr
    rw [hhit, ← average_add]
    exact average_mono fun tape => hitIndicator_append_le covered _ _ _ _
  have hfrac : average (fun digest : D => average fun tape : Fin N × Fin r → SigD =>
      if covered (final embed s.signed tape u) digest then (1 : ℝ≥0∞) else 0) ≤ top := by
    rw [average_comm, htop]
    refine average_mono fun tape => ?_
    rw [average_indicator]
    exact le_iSup (fun v => fraction covered (final embed s.signed tape v)) u
  calc average (fun digest => potential covered embed r (s.attempt u digest))
      ≤ average (fun digest : D => hit + average (fun tape : Fin N × Fin r → SigD =>
          if covered (final embed s.signed tape u) digest then (1 : ℝ≥0∞) else 0) +
          (s.budget - 1 : ℕ) * top) := average_mono hstep
    _ = average (fun _ : D => hit) + average (fun digest : D =>
          average fun tape : Fin N × Fin r → SigD =>
            if covered (final embed s.signed tape u) digest then (1 : ℝ≥0∞) else 0) +
          average (fun _ : D => (s.budget - 1 : ℕ) * top) := by
        rw [average_add, average_add]
    _ ≤ hit + top + (s.budget - 1 : ℕ) * top := by
        gcongr
        · exact average_le_of_le fun _ => le_rfl
        · exact average_le_of_le fun _ => le_rfl
    _ = potential covered embed r s := by
        obtain ⟨b, hb⟩ : ∃ b, s.budget = b + 1 := ⟨s.budget - 1, by omega⟩
        simp only [potential, hb, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, ← hhit, ← htop]
        ring

/-- Once a try is covered, the potential is at least 1. -/
theorem one_le_potential [Nonempty SigD]
    (hmono : ∀ L L' d, L ⊆ L' → covered L d → covered L' d) (s : State N SigD D)
    (hwin : ∃ a ∈ s.attempts, covered ((s.signed a.1).map (embed a.1)) a.2) :
    1 ≤ potential covered embed r s := by
  classical
  have hone : ∀ tape : Fin N × Fin r → SigD,
      hitIndicator covered s.attempts (final embed s.signed tape) = 1 := by
    intro tape
    obtain ⟨a, ha, hc⟩ := hwin
    have : ∃ a ∈ s.attempts, covered (final embed s.signed tape a.1) a.2 :=
      ⟨a, ha, hmono _ _ _ (by
        intro d hd
        simp only [final, List.map_append, List.mem_append]
        exact Or.inl hd) hc⟩
    simp [hitIndicator, this]
  simp only [potential, hone]
  rw [average_const]
  exact le_self_add

/-- At the start the potential is the tries times the expected largest covered fraction after
`r` signatures of every user. -/
theorem potential_init (q : ℕ) :
    potential covered embed r ⟨fun _ => [], [], q⟩ =
      q * average (fun tape : Fin N × Fin r → SigD =>
        maxFraction covered fun u => (List.ofFn fun n : Fin r => tape (u, n)).map (embed u)) := by
  have hfinal : ∀ tape : Fin N × Fin r → SigD, final embed (fun _ => []) tape =
      fun u => (List.ofFn fun n : Fin r => tape (u, n)).map (embed u) := by
    intro tape
    funext u
    simp [final]
  simp [potential, hitIndicator, hfinal, average]

end leanSphincs.MultiUser.Cover

end
