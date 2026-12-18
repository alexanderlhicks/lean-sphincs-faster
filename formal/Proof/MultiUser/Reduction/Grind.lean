module

public import Proof.MultiUser.Reduction.SignFrame

@[expose] public section

/-!
# The scan of a signature and the potential of the covered digests

A signature scans the candidates `R, R + 1, …` of its request (`signFrom`) until the index of the
digest of one lands, and then computes the digest and the tail (`signEnd`). Each candidate is one
digest call.

* A candidate whose call was answered with an index that lands can cost everything: the walk ends
  there. When the index does not land, the walk passes the point and loses nothing. The touched
  points of the request pay for this in the potential (`walkLoss`, `average_walkLoss_le_pull`).
* A candidate whose call was not answered gets a uniform answer. With probability `1 - landProb` its
  index does not land: the point is then never covered, because every signature digest lands
  (`coverGameX_reject_le`), and the walk goes on.
* Otherwise the digest is uniform over the kept instances of the user: when the user was asked for
  fewer than `r` messages, it is a slot of the tape of the future signatures (`average_signedX_le`),
  and the point of the signature does not count afterwards: it is the point of a signature of the
  game, or its instance is dead (`coverGameX_signEnd_le`). So the scan raises the potential by at
  most what the walk loses (`expectedValue_signFrom_le`).
* A signature for a user that was already asked for `r` messages or more does not raise the
  potential at all (`coverGameX_sign_exhausted_le`): afterwards the user was asked for more than `r`
  messages, so all its points are excluded and it has no signature digests, and the signature does
  not change the log at the points of the other users.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params] {N : ℕ} {σ : Type} {impl : QueryImpl (GameSpec N) (StateT σ ProbComp)}
  {V : SimView N σ} {J : GameState N → σ → Prop} {pk : Fin N → PublicKey}

/-! ## The signature digests after a signature -/

theorem openedBy_subset {O O' : List (Fin N × Index × Sel)} (h : O ⊆ O') (v : Fin N) :
    openedBy O v ⊆ openedBy O' v :=
  fun _ hd => mem_openedBy.mpr (h (mem_openedBy.mp hd))

/-- The signature digests grow with the opened indices, and shrink with the slots that were
used. -/
theorem finalL_subset {r : ℕ} {O O' : List (Fin N × Index × Sel)} (h : O ⊆ O')
    {ptr ptr' : Fin N → ℕ} (hptr : ∀ v, ptr v ≤ ptr' v)
    (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) (v : Fin N) :
    finalL O ptr' tape v ⊆ finalL O' ptr tape v := by
  by_cases hv : r < ptr' v
  · rw [finalL_of_lt _ _ _ hv]
    exact List.nil_subset _
  · have hv' : ptr v ≤ r := (hptr v).trans (by omega)
    rw [finalL_of_le _ _ _ (by omega), finalL_of_le _ _ _ hv']
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact List.mem_append_left _ (openedBy_subset h v hd)
    · refine List.mem_append_right _ ?_
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      exact List.mem_map.mpr ⟨d', (List.drop_sublist_drop_left _ (hptr v)).subset hd', rfl⟩

/-- **A signature on a kept instance is a slot of the tape**, while the user was asked for fewer
than `r` messages. -/
theorem finalL_append_place {r : ℕ} (O : List (Fin N × Index × Sel)) (ptr : Fin N → ℕ) (u : Fin N)
    (hlt : ptr u < r) (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel)
    (d : Fin (2 ^ subtreeHeight) × Sel) :
    finalL (O ++ [(u, placeDigest place u d)]) (fun v => ptr v + if u = v then 1 else 0) tape =
      finalL O ptr (Function.update tape (u, ⟨ptr u, hlt⟩) d) := by
  funext v
  by_cases hv : u = v
  · subst hv
    have hlen : ptr u < (List.ofFn fun n : Fin r =>
        Function.update tape (u, ⟨ptr u, hlt⟩) d (u, n)).length := by simpa using hlt
    have hopen : openedBy (O ++ [(u, placeDigest place u d)]) u =
        openedBy O u ++ [placeDigest place u d] := by
      unfold openedBy
      rw [List.filterMap_append]
      simp
    have hget : (List.ofFn fun n : Fin r =>
        Function.update tape (u, ⟨ptr u, hlt⟩) d (u, n))[ptr u]'hlen = d := by
      simp
    have hdrop : (List.ofFn fun n : Fin r =>
        Function.update tape (u, ⟨ptr u, hlt⟩) d (u, n)).drop (ptr u + 1) =
        (List.ofFn fun n : Fin r => tape (u, n)).drop (ptr u + 1) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.getElem_drop, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro heq
      have := congrArg (fun q : Fin N × Fin r => q.2.val) heq
      simp at this
      omega
    rw [finalL_of_le _ _ _ (by rw [ite_eq_left rfl]; omega), finalL_of_le _ _ _ hlt.le,
      hopen, ite_eq_left rfl, List.drop_eq_getElem_cons hlen, hget, hdrop, List.map_cons,
      List.append_assoc, List.singleton_append]
  · have hne : ∀ n : Fin r, (v, n) ≠ (u, (⟨ptr u, hlt⟩ : Fin r)) := fun n heq =>
      hv (congrArg Prod.fst heq).symm
    have hopen : openedBy (O ++ [(u, placeDigest place u d)]) v = openedBy O v := by
      unfold openedBy
      rw [List.filterMap_append]
      simp [hv]
    unfold finalL
    dsimp only
    simp only [hopen, hv, ↓reduceIte, Nat.add_zero, Function.update_of_ne (hne _)]

/-- The opened indices of a user after a signing request of another user. -/
theorem openedBy_after_ne (g : GameState N) {request : Fin N × Message}
    (found : Option (Signature × Index × Sel)) {v : Fin N} (hv : request.1 ≠ v) :
    openedBy (g.after request found).opened v = openedBy g.opened v := by
  unfold openedBy GameState.after
  dsimp only
  rw [List.filterMap_append]
  cases found <;> simp [hv]

/-- The signature digests of a user after a signing request of another user. -/
theorem finalL_after_ne {r : ℕ} (g : GameState N) {request : Fin N × Message}
    (found : Option (Signature × Index × Sel))
    (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) {v : Fin N} (hv : request.1 ≠ v) :
    finalL (g.after request found).opened (g.after request found).requests tape v =
      finalL g.opened g.requests tape v := by
  unfold finalL
  rw [openedBy_after_ne g found hv, g.requests_after_ne found hv]

/-! ## The potential after a signature -/

/-- **The potential of the covered digests after a signature** of the request with the
randomizer `R` and the digest `d`, for a log and dead instances from before the signature: the
point of the signature does not count. -/
noncomputable def signedX (pk : Fin N → PublicKey) (qH r : ℕ) (g : GameState N)
    (request : Fin N × Message) (R : Randomness) (ℓ : D → Option Rng)
    (dead : Fin N → Index → Prop) (d : Index × Sel) : ℝ≥0∞ :=
  coverX forsCovers pk ℓ (fun π => Excl r g π ∨ π = (request.1, request.2, R)) dead
    (qH - g.hashes)
    (finalL (r := r) (g.opened ++ [(request.1, d)])
      fun v => g.requests v + if request.1 = v then 1 else 0)

/-- **A signature on a uniform kept instance does not raise the potential on average**: its
digest is a slot of the tape. -/
theorem average_signedX_le (qH r : ℕ) {g : GameState N} (request : Fin N × Message)
    (hlt : g.requests request.1 < r) (R : Randomness) (ℓ : D → Option Rng)
    (dead : Fin N → Index → Prop) :
    average (fun d : Fin (2 ^ subtreeHeight) × Sel =>
        signedX pk qH r g request R ℓ dead (placeDigest place request.1 d)) ≤
      coverX forsCovers pk ℓ (Excl r g) dead (qH - g.hashes)
        (finalL (r := r) g.opened g.requests) := by
  refine le_trans (le_of_eq ?_) (coverX_mono (ℓ' := ℓ)
    (excl' := fun π => Excl r g π ∨ π = (request.1, request.2, R))
    (dead' := dead) (β' := qH - g.hashes) (L' := finalL (r := r) g.opened g.requests)
    le_rfl (fun tape fill ⟨π, ht, hex, hd, hc⟩ => ⟨π, ht, fun hs => hex (Or.inl hs), hd, hc⟩)
    fun _ => le_rfl)
  rw [← average_coverX_slot (covers := forsCovers) (pk := pk) ℓ
    (fun π => Excl r g π ∨ π = (request.1, request.2, R)) dead (qH - g.hashes)
    (finalL (r := r) g.opened g.requests) (request.1, ⟨g.requests request.1, hlt⟩)]
  refine congrArg average (funext fun d => ?_)
  unfold signedX
  exact congrArg (coverX forsCovers pk ℓ _ dead (qH - g.hashes))
    (funext fun tape => finalL_append_place g.opened g.requests request.1 hlt tape d)

/-- A request that is answered with no signature does not raise the potential. -/
theorem coverGameX_after_none_le (qH r : ℕ) (g : GameState N) (request : Fin N × Message)
    (z : σ) :
    coverGameX V pk qH r (g.after request none, z) ≤ coverGameX V pk qH r (g, z) := by
  have hO : (g.after request none).opened ⊆ g.opened := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact he
    · exact absurd he (by simp)
  have hsub : ∀ (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) (v : Fin N),
      finalL (g.after request none).opened (g.after request none).requests tape v ⊆
        finalL g.opened g.requests tape v := fun tape v =>
    finalL_subset hO (fun v => g.requests_le_after request none v) tape v
  unfold coverGameX
  refine coverX_mono le_rfl (fun tape fill => ?_)
    fun tape => maxFraction_mono forsCovers_mono (hsub tape)
  rintro ⟨π, hc⟩
  exact ⟨π, Counts.of_le rfl (Excl.after request none) (fun _ h => h) (hsub tape π.1) hc⟩

/-- **The potential after the end of a signature** at the candidate `R`, whose digest call was
answered with `y` in the step from `z` to `s₁`: at most the potential after a signature with the
digest of `y`, seen from `z`. The point of the signature does not count after the signature: the
game gave a signature with its randomizer, or its instance is dead. -/
theorem coverGameX_signEnd_le (hL : Laws V impl pk J) (hpk : Function.Injective pk) (qH r : ℕ)
    {g : GameState N} (request : Fin N × Message) (R : Randomness) {z s₁ : σ} {y : Rng}
    (hJ₁ : J g s₁)
    (hlog₁ : V.log s₁ = Function.update (V.log z) (dIn pk (request.1, request.2, R)) (some y))
    (hdead₁ : V.DeadLE z s₁) {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signEnd (pk request.1) request.1 request.2 R)).run s₁)) :
    coverGameX V pk qH r (g.after request w.1, w.2) ≤
      signedX pk qH r g request R (V.log z) (V.dead z) (ptD y.1) := by
  classical
  set π₀ : Pt N := (request.1, request.2, R) with hπ₀
  have hy : V.log s₁ (dIn pk π₀) = some y := by rw [hlog₁, Function.update_self]
  rw [run_signEnd_of_logged hL hJ₁ hy, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨hlogv, hdeadv, hnone⟩ := hL.tail_mem g s₁ request.1 _ _ v hJ₁ hv
  dsimp only
  have hO : (g.after request (v.1.map fun t =>
      ((⟨R, t.1, t.2⟩ : Signature), blockIndex y.1, digestLeaves (digestOfAnswer y.1)))).opened ⊆
      g.opened ++ [(request.1, ptD y.1)] := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · refine List.mem_append_right _ ?_
      cases hv1 : v.1 with
      | none =>
        rw [hv1] at he
        exact absurd he (by simp)
      | some t =>
        rw [hv1] at he
        exact he
  have hsub : ∀ (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) (u : Fin N),
      finalL (g.after request (v.1.map fun t =>
        ((⟨R, t.1, t.2⟩ : Signature), blockIndex y.1, digestLeaves (digestOfAnswer y.1)))).opened
        (g.after request (v.1.map fun t =>
        ((⟨R, t.1, t.2⟩ : Signature), blockIndex y.1,
          digestLeaves (digestOfAnswer y.1)))).requests tape u ⊆
      finalL (g.opened ++ [(request.1, ptD y.1)])
        (fun v => g.requests v + if request.1 = v then 1 else 0) tape u := fun tape u =>
    finalL_subset hO (fun u => le_of_eq (g.requests_after request _ u).symm) tape u
  unfold coverGameX signedX
  refine coverX_mono le_rfl (fun tape fill => ?_)
    fun tape => maxFraction_mono forsCovers_mono (hsub tape)
  rintro ⟨π, ht, hex, hd, hc⟩
  dsimp only at ht hex hd hc
  have hπ : π ≠ π₀ := by
    rintro rfl
    cases hv1 : v.1 with
    | none =>
      refine hd ?_
      have hdead := hnone hv1
      rw [hlogv] at ⊢
      rw [outs_of_logged hy]
      exact hdead
    | some t =>
      refine hex (Or.inl ?_)
      rw [hv1]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, _, rfl, rfl⟩
  have hlogπ : V.log v.2 (dIn pk π) = V.log z (dIn pk π) := by
    rw [hlogv, hlog₁, Function.update_of_ne fun heq => hπ (dIn_injective hpk heq)]
  rw [outs_congr hlogπ] at hd hc
  refine ⟨π, (touched_congr hlogπ).mp ht, ?_, fun hdead => hd (hdeadv _ _ (hdead₁ _ _ hdead)),
    digestCovered_mono forsCovers forsCovers_mono _ _ _ (hsub tape π.1) hc⟩
  rintro (hs | he)
  · exact hex (Excl.after request _ hs)
  · exact hπ he

/-- **A candidate whose index does not land does not raise the potential**: its point is never
covered, since every signature digest lands. -/
theorem coverGameX_reject_le (hpk : Function.Injective pk) (qH r : ℕ) {g : GameState N} (hO : OpenedLanded g) {z s₁ : σ}
    (π₀ : Pt N) {y : Rng} (hlog₁ : V.log s₁ = Function.update (V.log z) (dIn pk π₀) (some y))
    (hdead₁ : V.DeadLE z s₁) (hnl : ¬ Landed (blockIndex y.1)) :
    coverGameX V pk qH r (g, s₁) ≤ coverGameX V pk qH r (g, z) := by
  unfold coverGameX
  dsimp only
  refine coverX_mono le_rfl (fun tape fill => ?_) fun _ => le_rfl
  rintro ⟨π, hc⟩
  by_cases hπ : π = π₀
  · subst hπ
    refine absurd hc.2.2.2 (not_digestCovered_of_not_landed hO ?_)
    rw [hlog₁, outs_of_logged (Function.update_self _ _ _)]
    exact hnl
  · have hne : dIn pk π ≠ dIn pk π₀ := fun heq => hπ (dIn_injective hpk heq)
    refine ⟨π, Counts.of_le ?_ id (fun i hd => hdead₁ _ _ hd) (fun _ h => h) hc⟩
    rw [hlog₁, Function.update_of_ne hne]

/-! ## The scan -/

/-- A uniform answer is rejected with probability `1 - landProb`. -/
theorem average_reject (c : ℝ≥0∞) :
    average (fun y : Rng => if Landed (blockIndex y.1) then (0 : ℝ≥0∞) else c) =
      (1 - landProb) * c := by
  have hnl : average (fun y : Rng =>
      if Landed (blockIndex y.1) then (0 : ℝ≥0∞) else 1) = 1 - landProb := by
    refine ENNReal.eq_sub_of_add_eq landProb_ne_top ?_
    rw [← average_landed_first_rng, ← average_add]
    rw [show (fun y : Rng =>
        (if Landed (blockIndex y.1) then (0 : ℝ≥0∞) else 1) +
          (if Landed (blockIndex y.1) then (1 : ℝ≥0∞) else 0)) = fun _ => 1 from
      funext fun y => by split_ifs <;> simp, average_const]
  rw [← hnl, mul_comm, ← average_const_mul]
  refine congrArg average (funext fun y => ?_)
  split_ifs <;> simp

/-- **A uniform answer that lands gives a signature digest on a uniform kept instance**: on
average it does not raise the potential, while the user was asked for fewer than `r` messages. -/
theorem average_landed_signedX_le (qH r : ℕ) {g : GameState N} (request : Fin N × Message)
    (hlt : g.requests request.1 < r) (R : Randomness) (z : σ) :
    average (fun y : Rng => if Landed (blockIndex y.1) then
        min 1 (signedX pk qH r g request R (V.log z) (V.dead z) (ptD y.1)) else 0) ≤
      landProb * min 1 (coverGameX V pk qH r (g, z)) := by
  let F : Index × Sel → ℝ≥0∞ := fun d =>
    if Landed d.1 then min 1 (signedX pk qH r g request R (V.log z) (V.dead z) d) else 0
  calc average (fun y : Rng => if Landed (blockIndex y.1) then
        min 1 (signedX pk qH r g request R (V.log z) (V.dead z) (ptD y.1)) else 0)
      = average (fun b : HashOutput => F (ptD b)) :=
        average_rng_fst fun b => F (ptD b)
    _ = average F := average_ptD F
    _ = landProb * average (fun d : Fin (2 ^ subtreeHeight) × Sel =>
          min 1 (signedX pk qH r g request R (V.log z) (V.dead z)
            (placeDigest place request.1 d))) :=
        average_landed request.1 fun d =>
          min 1 (signedX pk qH r g request R (V.log z) (V.dead z) d)
    _ ≤ landProb * min 1 (coverGameX V pk qH r (g, z)) :=
        mul_le_mul' le_rfl (le_min (average_le_of_le fun _ => min_le_left _ _)
          ((average_mono fun _ => min_le_right _ _).trans
            (average_signedX_le qH r request hlt R (V.log z) (V.dead z))))

/-- **The scan of a signature**: in expectation, the potential of the covered digests after the
signature is at most the potential before it and the loss of the walk to the touched points of the
request, while the user was asked for fewer than `r` messages. -/
theorem expectedValue_signFrom_le (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    (qH r : ℕ) {g : GameState N} (hO : OpenedLanded g) (request : Fin N × Message)
    (hlt : g.requests request.1 < r) :
    ∀ n : ℕ, n ≤ digestAttemptLimit → ∀ (R : Randomness) (z : σ), J g z →
      expectedValue ((simulateQ impl (signFrom (pk request.1) request.1 request.2 n R)).run z)
          (fun w => min 1 (coverGameX V pk qH r (g.after request w.1, w.2))) ≤
        min 1 (coverGameX V pk qH r (g, z)) +
          walkLoss (1 - landProb) (fun R' => meet pk (V.log z) (request.1, request.2, R')) n R := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ R z _
    rw [run_signFrom_zero, expectedValue_pure]
    exact le_trans (min_le_min le_rfl (coverGameX_after_none_le qH r g request z)) le_self_add
  | succ n ih =>
    intro hn R z hJ
    have hP := landProb_le_one
    rw [run_signFrom_succ]
    rcases hfirst : V.log z (dIn pk (request.1, request.2, R)) with _ | y₀
    · -- the digest call of the candidate is answered now
      obtain ⟨next, hrun, hnext⟩ := hL.hash_fresh g z (request.1, request.2, R) hJ hfirst
      have hrun' : (impl (.inl (.inr (.inl (messageDigestInput (pk request.1).parameter
          (pk request.1).root request.2 R))))).run z =
          ((fun y => (y, next y)) <$> ($ᵗ Rng) : ProbComp (Rng × σ)) := hrun
      obtain ⟨W, hW⟩ : ∃ W : ℝ≥0∞, W = walkLoss (1 - landProb)
          (fun R' => meet pk (V.log z) (request.1, request.2, R')) n (R + 1) := ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = min 1 (coverGameX V pk qH r (g, z)) := ⟨_, rfl⟩
      have hmeet : meet pk (V.log z) (request.1, request.2, R) = .free := by
        unfold meet
        rw [hfirst]
      have hloss : walkLoss (1 - landProb)
          (fun R' => meet pk (V.log z) (request.1, request.2, R')) (n + 1) R =
          (1 - landProb) * W := by
        rw [walkLoss, hW, hmeet]
      have hJn : ∀ y, J g (next y) := fun y =>
        (hL.hash_mem g z _ (y, next y) hJ (by
          rw [hrun, support_map]
          exact ⟨y, by simp, rfl⟩)).1
      rw [hloss, ← hX, hrun', bind_map_left, expectedValue_bind, expectedValue_uniformSample]
      refine (average_mono (g := fun y : Rng =>
        (if Landed (blockIndex y.1) then
          min 1 (signedX pk qH r g request R (V.log z) (V.dead z) (ptD y.1)) else 0) +
        (if Landed (blockIndex y.1) then 0 else X + W)) fun y => ?_).trans ?_
      · obtain ⟨hly, hdy⟩ := hnext y
        dsimp only
        by_cases hl : Landed (blockIndex y.1)
        · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl, add_zero]
          exact expectedValue_le_const_of_support fun w hw => min_le_min le_rfl
            (coverGameX_signEnd_le hL hpk qH r request R (hJn y) hly hdy hw)
        · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, zero_add]
          refine (ih (by omega) (R + 1) (next y) (hJn y)).trans (add_le_add ?_ (le_of_eq ?_))
          · rw [hX]
            exact min_le_min le_rfl
              (coverGameX_reject_le hpk qH r hO (request.1, request.2, R) hly hdy hl)
          · rw [hW]
            refine walkLoss_congr _ n (R + 1) fun j hj => ?_
            rw [hly]
            refine meet_congr (Function.update_of_ne (fun heq => ?_) _ _)
            have hR : R + 1 + (j : Randomness) = R :=
              congrArg (fun π : Pt N => π.2.2) (dIn_injective hpk heq)
            refine walk_ne_start R (k := j + 1) (Nat.succ_pos j) ?_ ?_
            · have := digestAttemptLimit_lt
              omega
            · rw [walk_succ]
              exact hR
      · rw [average_add, average_reject]
        calc _ ≤ landProb * X + (1 - landProb) * (X + W) := by
              refine add_le_add ?_ le_rfl
              rw [hX]
              exact average_landed_signedX_le qH r request hlt R z
          _ = (landProb + (1 - landProb)) * X + (1 - landProb) * W := by ring
          _ = X + (1 - landProb) * W := by rw [add_tsub_cancel_of_le hP, one_mul]
    · -- the digest call of the candidate was answered before
      have hrun : (impl (.inl (.inr (.inl (messageDigestInput (pk request.1).parameter
          (pk request.1).root request.2 R))))).run z = (pure (y₀, z) : ProbComp (Rng × σ)) :=
        hL.hash_logged g z _ y₀ hJ hfirst
      rw [hrun, pure_bind]
      dsimp only
      by_cases hl : Landed (blockIndex y₀.1)
      · -- its index lands: the walk ends at a touched point and pays 1
        have hm : meet pk (V.log z) (request.1, request.2, R) = .stop := by
          unfold meet
          rw [hfirst]
          exact ite_eq_left hl
        rw [walkLoss, hm]
        exact le_trans (expectedValue_le_of_le _ fun _ => min_le_left _ _) le_add_self
      · -- its index does not land: the walk passes the point
        have hm : meet pk (V.log z) (request.1, request.2, R) = .pass := by
          unfold meet
          rw [hfirst]
          exact ite_eq_right hl
        rw [ite_eq_right hl, walkLoss, hm]
        exact ih (by omega) (R + 1) z hJ

/-! ## A user that was asked for `r` messages or more -/

/-- **A signature for a user that was already asked for `r` messages or more does not raise the
potential of the covered digests**: afterwards all its points are excluded and it has no signature
digests, and the signature changes the log only at its own points. -/
theorem coverGameX_sign_exhausted_le (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    (qH r : ℕ) {g : GameState N} {z : σ} (hJ : J g z) (request : Fin N × Message)
    (hge : r ≤ g.requests request.1) {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z)) :
    coverGameX V pk qH r (g.after request w.1, w.2) ≤ coverGameX V pk qH r (g, z) := by
  classical
  obtain ⟨-, hdead, -⟩ := frame_of_mem_signVia hL hJ hw
  have hex : (g.after request w.1).Exhausted r request.1 := by
    unfold GameState.Exhausted
    rw [GameState.requests_after, ite_eq_left rfl]
    omega
  have hsub : ∀ (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) (v : Fin N),
      finalL (g.after request w.1).opened (g.after request w.1).requests tape v ⊆
        finalL g.opened g.requests tape v := by
    intro tape v
    by_cases hv : request.1 = v
    · subst hv
      rw [finalL_of_lt _ _ _ hex]
      exact List.nil_subset _
    · rw [finalL_after_ne g w.1 tape hv]
  unfold coverGameX
  refine coverX_mono le_rfl (fun tape fill => ?_)
    fun tape => maxFraction_mono forsCovers_mono (hsub tape)
  rintro ⟨π, hc⟩
  have hu : π.1 ≠ request.1 := fun heq => hc.2.1 (Or.inr (heq ▸ hex))
  have hlog : V.log w.2 (dIn pk π) = V.log z (dIn pk π) :=
    log_of_mem_signVia hL hpk hJ hw fun heq => hu (congrArg Prod.fst heq)
  exact ⟨π, Counts.of_le hlog (Excl.after request w.1) (fun i hd => hdead _ _ hd)
    (hsub tape π.1) hc⟩

end leanSphincs.MultiUser.Core

end
