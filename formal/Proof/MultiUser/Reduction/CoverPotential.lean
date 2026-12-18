module

public import Proof.MultiUser.Reduction.Points

@[expose] public section

/-!
# The potential of the covered digests

The adversary wins the cover game of the scheme when the digest of some point is covered by the
signatures of its user. Its tries are the points whose digest calls it asks the unified oracle for;
the digests of the signatures fall on the kept instances of their users.

`coverX` is the potential of this game, for a log of the unified oracle and lists of signature
digests that depend on a tape of future signatures. It averages, over a uniform `fill` of the
calls that were not answered and over the tape, the indicator that some touched point is covered
(`hit`), and adds `β` times the largest covered fraction of a user (`β` is the number of hash calls
that are left).

An answer of the unified oracle to the digest call of a point that was not answered does not raise
the potential on average when it uses up one of the hash calls (`average_coverX_update_le`): the
digest of the point was open, its answer is the point's coordinate of the `fill`, a uniform answer
gives a uniform digest (`average_ptD`), and it is covered with the covered fraction of its user. A
signature digest that is uniform over the kept instances is one coordinate of the tape
(`average_coverX_slot`).

`Meet` is what the walk of the randomizers of a request meets at a point (used by
`Reduction/Walk.lean` and the potential of the game).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params] {N r : ℕ} (covers : List Sel → Sel → Prop) (pk : Fin N → PublicKey)

/-! ## A covered point -/

/-- **The point counts**: its digest call was answered, it is not excluded, the instance of its
digest is not dead for its user, and its digest is covered by the signature digests of its user.
The digest is that of the answer of the log, or of `fill` if the call was not answered. -/
def Counts (ℓ : D → Option Rng) (excl : Pt N → Prop) (dead : Fin N → Index → Prop)
    (lists : Fin N → List (Index × Sel)) (fill : Fill N) (π : Pt N) : Prop :=
  Touched pk ℓ π ∧ ¬ excl π ∧ ¬ dead π.1 (ptD (outs pk ℓ fill π)).1 ∧
    DigestCovered covers (lists π.1) (ptD (outs pk ℓ fill π))

open Classical in
/-- The indicator that some point counts. -/
noncomputable def hit (ℓ : D → Option Rng) (excl : Pt N → Prop) (dead : Fin N → Index → Prop)
    (lists : Fin N → List (Index × Sel)) (fill : Fill N) : ℝ≥0∞ :=
  if ∃ π : Pt N, Counts covers pk ℓ excl dead lists fill π then 1 else 0

variable {covers pk}

theorem hit_le_one {ℓ : D → Option Rng} {excl : Pt N → Prop} {dead : Fin N → Index → Prop}
    {lists : Fin N → List (Index × Sel)} {fill : Fill N} :
    hit covers pk ℓ excl dead lists fill ≤ 1 := by
  unfold hit
  split_ifs
  · exact le_rfl
  · exact bot_le

/-- The indicator grows with what counts. -/
theorem hit_mono {pk' : Fin N → PublicKey} {ℓ ℓ' : D → Option Rng} {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Index → Prop} {lists lists' : Fin N → List (Index × Sel)}
    {fill fill' : Fill N}
    (h : (∃ π, Counts covers pk' ℓ' excl' dead' lists' fill' π) →
      ∃ π, Counts covers pk ℓ excl dead lists fill π) :
    hit covers pk' ℓ' excl' dead' lists' fill' ≤ hit covers pk ℓ excl dead lists fill := by
  unfold hit
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact bot_le
  · exact le_rfl

theorem hit_le_add {ℓ ℓ' : D → Option Rng} {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Index → Prop} {lists lists' : Fin N → List (Index × Sel)}
    {fill fill' : Fill N} {Q : Prop} [Decidable Q]
    (h : (∃ π, Counts covers pk ℓ' excl' dead' lists' fill' π) →
      (∃ π, Counts covers pk ℓ excl dead lists fill π) ∨ Q) :
    hit covers pk ℓ' excl' dead' lists' fill' ≤
      hit covers pk ℓ excl dead lists fill + if Q then 1 else 0 := by
  unfold hit
  split_ifs with h1 h2 h3 h3
  · exact le_self_add
  · exact le_self_add
  · exact le_add_self
  · rcases h h1 with h' | h'
    · exact absurd h' h2
    · exact absurd h' h3
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact bot_le

variable (covers pk)

/-- The probability, over a uniform `fill`, that some point counts. -/
noncomputable def hitAvg (ℓ : D → Option Rng) (excl : Pt N → Prop) (dead : Fin N → Index → Prop)
    (lists : Fin N → List (Index × Sel)) : ℝ≥0∞ :=
  average fun fill : Fill N => hit covers pk ℓ excl dead lists fill

variable {covers pk}

theorem hitAvg_le_one {ℓ : D → Option Rng} {excl : Pt N → Prop} {dead : Fin N → Index → Prop}
    {lists : Fin N → List (Index × Sel)} : hitAvg covers pk ℓ excl dead lists ≤ 1 :=
  average_le_of_le fun _ => hit_le_one

/-- **A new answer to the digest call of a point.** On average over the answer, the probability
that some point counts grows by at most the covered fraction of the point's user: the call was not
answered, so the digest of the point is uniform. -/
theorem average_hitAvg_update_le (hpk : Function.Injective pk) {ℓ : D → Option Rng}
    (excl : Pt N → Prop) (dead : Fin N → Index → Prop) (lists : Fin N → List (Index × Sel))
    {π : Pt N} (hnone : ℓ (dIn pk π) = none) :
    average (fun y : Rng =>
        hitAvg covers pk (Function.update ℓ (dIn pk π) (some y)) excl dead lists) ≤
      hitAvg covers pk ℓ excl dead lists + fraction (DigestCovered covers) (lists π.1) := by
  classical
  have hπ : ¬ Touched pk ℓ π := by
    unfold Touched
    rw [hnone]
    exact Bool.false_ne_true
  have hpt : ∀ (y : Rng) (fill : Fill N),
      hit covers pk (Function.update ℓ (dIn pk π) (some y)) excl dead lists fill ≤
        hit covers pk ℓ excl dead lists (Function.update fill π y.1) +
          (if DigestCovered covers (lists π.1) (ptD (Function.update fill π y.1 π))
            then 1 else 0) := by
    intro y fill
    refine hit_le_add ?_
    rintro ⟨π', ht, hex, hd, hc⟩
    rw [outs_update hpk hnone] at hd hc
    by_cases hπ' : Touched pk ℓ π'
    · exact Or.inl ⟨π', hπ', hex, hd, hc⟩
    · have hπeq : π' = π := ((touched_update hpk y π').mp ht).resolve_left hπ'
      subst hπeq
      right
      rw [outs_of_not_touched hπ] at hc
      exact hc
  let G : Fill N → ℝ≥0∞ := fun fill =>
    hit covers pk ℓ excl dead lists fill +
      (if DigestCovered covers (lists π.1) (ptD (fill π)) then 1 else 0)
  calc average (fun y : Rng =>
        hitAvg covers pk (Function.update ℓ (dIn pk π) (some y)) excl dead lists)
      ≤ average fun y : Rng => average fun fill : Fill N => G (Function.update fill π y.1) :=
        average_mono fun y => average_mono fun fill => hpt y fill
    _ = average fun b : HashOutput => average fun fill : Fill N => G (Function.update fill π b) :=
        average_rng_fst fun b => average fun fill : Fill N => G (Function.update fill π b)
    _ = average G := average_average_update π G
    _ = hitAvg covers pk ℓ excl dead lists + average fun fill : Fill N =>
          (if DigestCovered covers (lists π.1) (ptD (fill π)) then (1 : ℝ≥0∞) else 0) :=
        average_add _ _
    _ = hitAvg covers pk ℓ excl dead lists + fraction (DigestCovered covers) (lists π.1) := by
        congr 1
        rw [average_fill_point π fun b =>
            if DigestCovered covers (lists π.1) (ptD b) then (1 : ℝ≥0∞) else 0,
          average_ptD fun d => if DigestCovered covers (lists π.1) d then (1 : ℝ≥0∞) else 0,
          average_indicator]
        rfl

/-! ## The potential -/

variable (covers pk)

/-- **The potential of the covered digests**: over a uniform tape of future signature digests on
kept instances, the probability that some point counts, and `β` times the largest covered fraction
of a user. -/
noncomputable def coverX (ℓ : D → Option Rng) (excl : Pt N → Prop) (dead : Fin N → Index → Prop)
    (β : ℕ) (L : (Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) → Fin N → List (Index × Sel)) :
    ℝ≥0∞ :=
  average fun tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel =>
    hitAvg covers pk ℓ excl dead (L tape) + β * maxFraction (DigestCovered covers) (L tape)

variable {covers pk}

/-- More opened selections cover a larger fraction. -/
theorem maxFraction_mono (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s)
    {Ls Ls' : Fin N → List (Index × Sel)} (h : ∀ u, Ls' u ⊆ Ls u) :
    maxFraction (DigestCovered covers) Ls' ≤ maxFraction (DigestCovered covers) Ls := by
  classical
  unfold maxFraction
  refine iSup_mono fun u => ?_
  unfold fraction
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) _
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, digestCovered_mono covers hmono _ _ d (h u) hd.2⟩

/-- The potential grows with what counts, with the covered fractions and with `β`. -/
theorem coverX_mono {pk' : Fin N → PublicKey} {ℓ ℓ' : D → Option Rng} {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Index → Prop} {β β' : ℕ}
    {L L' : (Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) → Fin N → List (Index × Sel)}
    (hβ : β' ≤ β)
    (hhit : ∀ tape fill, (∃ π, Counts covers pk' ℓ' excl' dead' (L' tape) fill π) →
      ∃ π, Counts covers pk ℓ excl dead (L tape) fill π)
    (hfrac : ∀ tape, maxFraction (DigestCovered covers) (L' tape) ≤
      maxFraction (DigestCovered covers) (L tape)) :
    coverX covers pk' ℓ' excl' dead' β' L' ≤ coverX covers pk ℓ excl dead β L := by
  unfold coverX
  refine average_mono fun tape => add_le_add ?_ ?_
  · exact average_mono fun fill => hit_mono (hhit tape fill)
  · exact mul_le_mul' (Nat.cast_le.mpr hβ) (hfrac tape)

/-- **A new answer to the digest call of a point uses up a hash call.** On average over the answer,
the potential with `β - 1` is at most the potential with `β`, when the call was not answered. -/
theorem average_coverX_update_le (hpk : Function.Injective pk) {ℓ : D → Option Rng}
    (excl : Pt N → Prop) (dead : Fin N → Index → Prop) {β : ℕ} (hβ : 0 < β)
    (L : (Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) → Fin N → List (Index × Sel))
    {π : Pt N} (hnone : ℓ (dIn pk π) = none) :
    average (fun y : Rng =>
        coverX covers pk (Function.update ℓ (dIn pk π) (some y)) excl dead (β - 1) L) ≤
      coverX covers pk ℓ excl dead β L := by
  unfold coverX
  rw [average_comm]
  refine average_mono fun tape => ?_
  rw [average_add, average_const]
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_comm ((b : ℝ≥0∞) * _), ← add_assoc]
  refine add_le_add ((average_hitAvg_update_le hpk excl dead (L tape) hnone).trans
    (add_le_add le_rfl ?_)) le_rfl
  exact le_iSup (fun v => fraction (DigestCovered covers) (L tape v)) π.1

/-- **A uniform signature digest is a coordinate of the tape.** -/
theorem average_coverX_slot (ℓ : D → Option Rng) (excl : Pt N → Prop)
    (dead : Fin N → Index → Prop) (β : ℕ)
    (L : (Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) → Fin N → List (Index × Sel))
    (slot : Fin N × Fin r) :
    average (fun d : Fin (2 ^ subtreeHeight) × Sel =>
        coverX covers pk ℓ excl dead β fun tape => L (Function.update tape slot d)) =
      coverX covers pk ℓ excl dead β L :=
  average_average_update slot fun tape =>
    hitAvg covers pk ℓ excl dead (L tape) + β * maxFraction (DigestCovered covers) (L tape)

/-! ## What the walk of a request meets -/

/-- What the walk of the randomizers of a request meets at a point. -/
inductive Meet
  /-- The digest call was answered and its index lands: the walk ends here. -/
  | stop
  /-- The digest call was answered and its index does not land: the walk goes on. -/
  | pass
  /-- Some other call of the point was answered, the digest call was not (with one digest call,
  this does not happen; kept for the weights of `pullWeight`). -/
  | ajar
  /-- No call of the point was answered. -/
  | free
deriving DecidableEq

end leanSphincs.MultiUser.Core

end
