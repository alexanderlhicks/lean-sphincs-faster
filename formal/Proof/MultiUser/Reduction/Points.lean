module

public import Proof.MultiUser.Reduction.Game
public import Proof.MultiUser.Unified.Replay
public import Proof.MultiUser.Cover.Instance
public import Proof.MultiUser.Infrastructure.Product
public import Proof.Scheme.DigestView
public import Proof.Scheme.Domains

@[expose] public section

/-!
# The points of the message digest

A point is a user, a message and a randomizer: what a message digest is taken of. The digest of a
point is one call of the unified oracle, at the Keccak-256 input `dIn pk π` (`digestCalls_eq_one`),
and it reads the Keccak-256 component of the answer only (`evalH_messageDigest`). While this call is
not answered, the digest of the point is open: `outs` completes the answers of a log with those of
a `fill`, and a uniform `fill` describes what the random oracle will answer.

The index and the selection of the digest of an answer `y` are `ptD y`. Uniform answers give a
uniform index and a uniform selection (`average_ptD`, from `digestSplit_bijective` and
`splitCalls_bijective`).

The signatures of a user fall on its kept instances, the indices below `2 ^ subtreeHeight`; `place`
puts kept instance `i` at index `i`, for every user.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover Security

variable [Params] {N : ℕ}

/-! ## Averages over products and functions -/

omit [Params] in
/-- Averaging a function of the first component over pairs is averaging over the first component. -/
theorem average_comp_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (g : α → ℝ≥0∞) :
    average (fun p : α × β => g p.1) = average g := by
  rw [average_prod]
  exact congrArg average (funext fun x => average_const (g x))

/-- Averaging a function of the Keccak-256 component of a uniform answer of the unified oracle is
averaging over Keccak-256 outputs. -/
theorem average_rng_fst (g : HashOutput → ℝ≥0∞) : average (fun y : Rng => g y.1) = average g :=
  average_comp_fst g

omit [Params] in
/-- The answer to one coordinate of a uniform function is uniform. -/
theorem average_coord {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [Nonempty β] (x : α)
    (g : β → ℝ≥0∞) : average (fun o : α → β => g (o x)) = average g := by
  have h := average_average_update x fun o : α → β => g (o x)
  simp only [Function.update_self, average_const] at h
  exact h.symm

/-! ## The call of a digest -/

/-- A point: a user, a message and a randomizer. -/
abbrev Pt (N : ℕ) := Fin N × Message × Randomness

/-- The unified-oracle input of the digest call of a point: the Keccak-256 input
`R ‖ P ‖ root ‖ M'` under the public key of its user. -/
def dIn (pk : Fin N → PublicKey) (π : Pt N) : D :=
  .inl (messageDigestInput (pk π.1).parameter (pk π.1).root π.2.1 π.2.2)

/-- The digest calls of the points have different inputs, when the public keys of the users are
different. -/
theorem dIn_injective {pk : Fin N → PublicKey} (hpk : Function.Injective pk) :
    Function.Injective (dIn pk) := by
  intro π π' h
  obtain ⟨hP, hroot, hm, hR⟩ := messageDigestInput_injective (Sum.inl_injective h)
  have hk : pk π.1 = pk π'.1 :=
    calc pk π.1 = ⟨(pk π.1).root, (pk π.1).parameter⟩ := rfl
      _ = ⟨(pk π'.1).root, (pk π'.1).parameter⟩ := by rw [hroot, hP]
      _ = pk π'.1 := rfl
  exact Prod.ext (hpk hk) (Prod.ext hm hR)

/-- Running `n` computations in a row under a function in place of the oracle gives their values. -/
theorem evalH_sequenceFin {α : Type} (H : HashFun) {n : ℕ}
    (computation : Fin n → OracleComp SchemeHashSpec α) :
    evalH H (sequenceFin computation) = fun i => evalH H (computation i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    simp only [sequenceFin, evalH_bind, evalH_pure, ih]
    cases i using Fin.cases <;> rfl

/-- **The digest under a function in place of the oracle**: the digest cut from the Keccak-256
component of the answer at the digest's input. -/
theorem evalH_messageDigest (H : HashFun) (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) :
    evalH H (messageDigest parameter root message randomness : OracleComp SchemeHashSpec _) =
      truncateMessageDigest fun _ =>
        (H (.inl (messageDigestInput parameter root message randomness))).1 := by
  simp only [messageDigest, evalH_bind, evalH_pure, evalH_sequenceFin]
  rfl

/-! ## Logs and fills -/

/-- Answers to the digest calls of all points. -/
abbrev Fill (N : ℕ) := Pt N → HashOutput

/-- The digest call of the point was answered. -/
def Touched (pk : Fin N → PublicKey) (ℓ : D → Option Rng) (π : Pt N) : Prop :=
  (ℓ (dIn pk π)).isSome = true

instance (pk : Fin N → PublicKey) (ℓ : D → Option Rng) (π : Pt N) :
    Decidable (Touched pk ℓ π) :=
  inferInstanceAs (Decidable ((ℓ (dIn pk π)).isSome = true))

/-- The answer to the digest call of a point: the Keccak-256 component of the answer of the log,
and that of `fill` if the call was not answered. -/
def outs (pk : Fin N → PublicKey) (ℓ : D → Option Rng) (fill : Fill N) (π : Pt N) : HashOutput :=
  match ℓ (dIn pk π) with
  | some y => y.1
  | none => fill π

variable {pk : Fin N → PublicKey} {ℓ ℓ' : D → Option Rng} {π : Pt N}

/-- When the digest call of a point was answered, its answer is that of the log. -/
theorem outs_of_logged {y : Rng} (h : ℓ (dIn pk π) = some y) (fill : Fill N) :
    outs pk ℓ fill π = y.1 := by
  unfold outs
  rw [h]

/-- The answer to the call of a point that was not touched is that of `fill`. -/
theorem outs_of_not_touched (h : ¬ Touched pk ℓ π) (fill : Fill N) : outs pk ℓ fill π = fill π := by
  unfold outs
  rcases hi : ℓ (dIn pk π) with _ | y
  · rfl
  · exact absurd (by unfold Touched; rw [hi]; rfl) h

theorem touched_congr (h : ℓ' (dIn pk π) = ℓ (dIn pk π)) : Touched pk ℓ' π ↔ Touched pk ℓ π := by
  unfold Touched
  rw [h]

theorem outs_congr (h : ℓ' (dIn pk π) = ℓ (dIn pk π)) (fill : Fill N) :
    outs pk ℓ' fill π = outs pk ℓ fill π := by
  unfold outs
  rw [h]

/-- A new answer to the call of a point, in the log, is its Keccak-256 component in `fill`. -/
theorem outs_update (hpk : Function.Injective pk) (hnone : ℓ (dIn pk π) = none) (y : Rng)
    (fill : Fill N) (π' : Pt N) :
    outs pk (Function.update ℓ (dIn pk π) (some y)) fill π' =
      outs pk ℓ (Function.update fill π y.1) π' := by
  by_cases hπ : π' = π
  · subst hπ
    unfold outs
    rw [Function.update_self, hnone, Function.update_self]
  · have hne : dIn pk π' ≠ dIn pk π := fun h => hπ (dIn_injective hpk h)
    unfold outs
    rw [Function.update_of_ne hne, Function.update_of_ne hπ]

/-- A new answer to the call of a point touches this point only. -/
theorem touched_update (hpk : Function.Injective pk) (y : Rng) (π' : Pt N) :
    Touched pk (Function.update ℓ (dIn pk π) (some y)) π' ↔ Touched pk ℓ π' ∨ π' = π := by
  by_cases hπ : π' = π
  · subst hπ
    simp [Touched]
  · have hne : dIn pk π' ≠ dIn pk π := fun h => hπ (dIn_injective hpk h)
    simp only [Touched, Function.update_of_ne hne, hπ, or_false]

/-- The answers that a uniform `fill` gives to the call of one point are uniform. -/
theorem average_fill_point (π : Pt N) (g : HashOutput → ℝ≥0∞) :
    average (fun fill : Fill N => g (fill π)) = average g :=
  average_coord π g

/-! ## The digest of an answer -/

/-- The digest cut from the answer to the digest call. -/
def digestOfAnswer (y : HashOutput) : MessageDigest := truncateMessageDigest fun _ => y

/-- The index and the selection of the digest cut from the answer to the digest call. -/
def ptD (y : HashOutput) : Index × Sel :=
  (blockIndex y, digestLeaves (digestOfAnswer y))

/-- The index and the selection of an answer are the full view of its digest. -/
theorem ptD_eq_fullDigestView (y : HashOutput) : ptD y = fullDigestView (digestOfAnswer y) := by
  unfold ptD fullDigestView digestOfAnswer
  rw [digestIndex_truncate]

/-- The digest of a point under a function in place of the oracle is the digest of the answer at
its input. -/
theorem evalH_messageDigest_dIn (H : HashFun) (π : Pt N) :
    evalH H (messageDigest (pk π.1).parameter (pk π.1).root π.2.1 π.2.2 :
      OracleComp SchemeHashSpec _) = digestOfAnswer (H (dIn pk π)).1 :=
  evalH_messageDigest H _ _ _ _

/-- The one digest call, as a function of the calls. -/
def answerEquiv : HashOutput ≃ (DigestCall → HashOutput) where
  toFun y := fun _ => y
  invFun o := o firstCall
  left_inv _ := rfl
  right_inv o := funext fun c => by rw [digestCall_eq_first c]

/-- **The digest is balanced**: a uniform answer gives a uniform index and a uniform selection. -/
theorem average_ptD (f : Index × Sel → ℝ≥0∞) :
    average (fun y : HashOutput => f (ptD y)) = average f := by
  have hne1 : Nonempty (Fin (2 ^ (hashOutputBits * digestCalls - messageDigestBits))) :=
    ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hne2 : Nonempty DigestRest :=
    ⟨(⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)⟩
  simp only [ptD_eq_fullDigestView]
  calc average (fun y : HashOutput => f (fullDigestView (digestOfAnswer y)))
      = average (fun o : DigestCall → HashOutput => f (fullDigestView (splitCalls o).1)) :=
        average_equiv answerEquiv fun o => f (fullDigestView (splitCalls o).1)
    _ = average (fun p : MessageDigest × Fin (2 ^ (hashOutputBits * digestCalls - messageDigestBits)) =>
          f (fullDigestView p.1)) :=
        average_equiv (Equiv.ofBijective _ splitCalls_bijective) fun p => f (fullDigestView p.1)
    _ = average (fun md : MessageDigest => f (fullDigestView md)) :=
        average_comp_fst fun md => f (fullDigestView md)
    _ = average (fun p : FullDigestView × DigestRest => f p.1) :=
        average_equiv (Equiv.ofBijective _ digestSplit_bijective) fun p => f p.1
    _ = average f := average_comp_fst f

/-! ## The kept instances -/

theorem two_pow_subtreeHeight_le : 2 ^ subtreeHeight ≤ 2 ^ totalHeight :=
  Nat.pow_le_pow_right (by decide) Params.subtreeHeight_le

/-- The kept instance `i` of a user, among all instances: the index `i`. -/
def place (_u : Fin N) (i : Fin (2 ^ subtreeHeight)) : Index :=
  Fin.castLE two_pow_subtreeHeight_le i

theorem landed_iff (index : Index) : Landed index ↔ index.val < 2 ^ subtreeHeight := by
  unfold Landed
  rw [Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos subtreeHeight
  omega

theorem place_injective (u : Fin N) : Function.Injective (place u) :=
  Fin.castLE_injective two_pow_subtreeHeight_le

/-- A kept instance lies in the kept subtree. -/
theorem landed_place (u : Fin N) (i : Fin (2 ^ subtreeHeight)) : Landed (place u i) :=
  (landed_iff _).mpr i.isLt

/-- An instance in the kept subtree is a kept instance. -/
theorem exists_place_of_landed (u : Fin N) {index : Index} (h : Landed index) :
    ∃ i, place u i = index :=
  ⟨⟨index.val, (landed_iff _).mp h⟩, Fin.ext rfl⟩

end leanSphincs.MultiUser.Core

end
