module

public import Proof.Spec.Twin
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.Spec.ForwardQueries

open Model

abbrev Fwd := KeccakState →ₒ KeccakState
abbrev FwdComp := OracleComp Fwd

def queryForward (x : KeccakState) : FwdComp KeccakState := liftM (Fwd.query x)

def toModel : QueryImpl Fwd Perm := fun x => queryPermutation x

def forwardHashes : Hashes FwdComp where
  keccak256 data := Keccak.digestBytes <$> Keccak.keccak256With queryForward data
  shake256 data n := Vector.toList <$> Keccak.shake256With queryForward data n

def Lifts {α : Type} (x : Perm α) (y : FwdComp α) : Prop :=
  simulateQ toModel y = x

section Lifts

variable {α β γ : Type}


theorem Lifts.of_pure (a : α) : Lifts (Pure.pure a) (Pure.pure a) := by
  simp only [Lifts, simulateQ_pure]


theorem Lifts.bind {x : Perm α} {y : FwdComp α} {f : α → Perm β} {g : α → FwdComp β}
    (hx : Lifts x y) (hf : ∀ a, Lifts (f a) (g a)) : Lifts (x >>= f) (y >>= g) := by
  unfold Lifts at *
  simp only [simulateQ_bind, hx, hf]


theorem Lifts.map {x : Perm α} {y : FwdComp α} (hx : Lifts x y) (f : α → β) :
    Lifts (f <$> x) (f <$> y) := by
  unfold Lifts at *
  simp only [simulateQ_map, hx]


theorem Lifts.ite {c : Prop} {_ : Decidable c} {x x' : Perm α} {y y' : FwdComp α}
    (h : Lifts x y) (h' : Lifts x' y') :
    Lifts (if c then x else x') (if c then y else y') := by
  split <;> assumption


theorem Lifts.mapM {f : γ → Perm β} {g : γ → FwdComp β} (h : ∀ a, Lifts (f a) (g a)) (l : List γ) :
    Lifts (l.mapM f) (l.mapM g) := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ Lifts.of_pure _


theorem Lifts.foldlM {f : β → γ → Perm β} {g : β → γ → FwdComp β} (h : ∀ s a, Lifts (f s a) (g s a))
    (l : List γ) (s : β) : Lifts (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil]
    exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

/-! ### The sponges -/


theorem Lifts.queryPermutation (x : KeccakState) :
    Lifts (queryPermutation x) (queryForward x) := by
  simp [Lifts, queryForward, toModel]


theorem Lifts.absorbWith {π : KeccakState → Perm KeccakState} {π' : KeccakState → FwdComp KeccakState}
    (h : ∀ x, Lifts (π x) (π' x)) (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
      Lifts (Keccak.absorbWith π first n s d) (Keccak.absorbWith π' first n s d)
  | 0, _, _ => h _
  | n + 1, _, _ => (h _).bind fun _ ↦ Lifts.absorbWith h first n _ _


theorem Lifts.squeezeWith {π : KeccakState → Perm KeccakState} {π' : KeccakState → FwdComp KeccakState}
    (h : ∀ x, Lifts (π x) (π' x)) : ∀ (more : ℕ) (s : KeccakState),
      Lifts (Keccak.squeezeWith π more s) (Keccak.squeezeWith π' more s)
  | 0, _ => Lifts.of_pure _
  | more + 1, _ => (h _).bind fun _ ↦ (Lifts.squeezeWith h more _).bind fun _ ↦ Lifts.of_pure _


theorem Lifts.keccak256With {π : KeccakState → Perm KeccakState}
    {π' : KeccakState → FwdComp KeccakState} (h : ∀ x, Lifts (π x) (π' x)) (data : List UInt8) :
    Lifts (Keccak.keccak256With π data) (Keccak.keccak256With π' data) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ Lifts.of_pure _


theorem Lifts.shake256With {π : KeccakState → Perm KeccakState}
    {π' : KeccakState → FwdComp KeccakState} (h : ∀ x, Lifts (π x) (π' x)) (data : List UInt8)
    (length : ℕ) :
    Lifts (Keccak.shake256With π data length) (Keccak.shake256With π' data length) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ (Lifts.squeezeWith h _ _).bind fun _ ↦ Lifts.of_pure _

end Lifts

section Scheme



theorem lifts_keccak256 (data : Bytes) :
    Lifts (keccak256 data) (forwardHashes.keccak256 data) :=
  (Lifts.keccak256With Lifts.queryPermutation data).map Keccak.digestBytes


theorem lifts_shake256 (data : Bytes) (length : ℕ) :
    Lifts (shake256 data length) (forwardHashes.shake256 data length) :=
  (Lifts.shake256With Lifts.queryPermutation data length).map Vector.toList

/-! ### The scheme, function by function: each returns the value of its twin over `hashesOf σ` -/

theorem lifts_th (P address x : Bytes) :
    Lifts (th P address x) (Gen.th forwardHashes P address x) :=
  (lifts_keccak256 _).map _

theorem lifts_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    Lifts (secrets P S count address) (Gen.secrets forwardHashes P S count address) :=
  (lifts_shake256 _ _).map _


theorem lifts_merkle {node : ℕ → ℕ → Bytes → Perm Bytes} {node' : ℕ → ℕ → Bytes → FwdComp Bytes}
    (h : ∀ z i x, Lifts (node z i x) (node' z i x)) : ∀ (height : ℕ) (leaves : List Bytes),
      Lifts (merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, _ => Lifts.of_pure _
  | height + 1, leaves => by
    rw [merkle, Gen.merkle]
    exact (lifts_merkle h height leaves).bind fun _ ↦
      (Lifts.mapM (fun _ ↦ h _ _ _) _).bind fun _ ↦ Lifts.of_pure _


theorem lifts_climb {node : ℕ → ℕ → Bytes → Perm Bytes} {node' : ℕ → ℕ → Bytes → FwdComp Bytes}
    (h : ∀ z i x, Lifts (node z i x) (node' z i x)) (value : Bytes) (index : ℕ)
    (path : List Bytes) :
    Lifts (climb node value index path) (Gen.climb node' value index path) :=
  Lifts.foldlM (fun _ ⟨_, _⟩ ↦ h _ _ _) _ _

theorem lifts_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Lifts (chain P layer tree leaf i value start stop)
      (Gen.chain forwardHashes P layer tree leaf i value start stop) :=
  Lifts.foldlM (fun _ _ ↦ lifts_th _ _ _) _ _

theorem lifts_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Lifts (digits P layer tree leaf M counter)
      (Gen.digits forwardHashes P layer tree leaf M counter) :=
  ((lifts_keccak256 _).map _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) :
    Lifts (wotsSecrets P S layer tree leaf) (Gen.wotsSecrets forwardHashes P S layer tree leaf) :=
  lifts_secrets _ _ _ _

theorem lifts_wotsPk (P S : Bytes) (layer tree leaf : ℕ) :
    Lifts (wotsPk P S layer tree leaf) (Gen.wotsPk forwardHashes P S layer tree leaf) :=
  (lifts_wotsSecrets _ _ _ _ _).bind fun _ ↦
    (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain _ _ _ _ _ _ _ _) _).bind fun _ ↦ lifts_th _ _ _

theorem lifts_wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : ∀ attempts c : ℕ,
    Lifts (wotsCounter P layer tree leaf M attempts c)
      (Gen.wotsCounter forwardHashes P layer tree leaf M attempts c)
  | 0, _ => Lifts.of_pure _
  | attempts + 1, c => by
    rw [wotsCounter, Gen.wotsCounter]
    exact (lifts_digits _ _ _ _ _ _).bind fun _ ↦
      Lifts.ite (Lifts.of_pure _) (lifts_wotsCounter P layer tree leaf M attempts (c + 1))

theorem lifts_wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    Lifts (wotsSign P S layer tree leaf M) (Gen.wotsSign forwardHashes P S layer tree leaf M) := by
  unfold wotsSign Gen.wotsSign
  exact (lifts_wotsCounter _ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some (_, _) => (lifts_wotsSecrets _ _ _ _ _).bind fun _ ↦
        (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain _ _ _ _ _ _ _ _) _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    Lifts (wotsPkFromSig P layer tree leaf M sig)
      (Gen.wotsPkFromSig forwardHashes P layer tree leaf M sig) :=
  (lifts_digits _ _ _ _ _ _).bind fun _ ↦
    Lifts.ite (Lifts.of_pure _)
      ((Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain _ _ _ _ _ _ _ _) _).bind fun _ ↦
        (lifts_th _ _ _).map _)

theorem lifts_treeNode (P : Bytes) (layer tree z i : ℕ) (x : Bytes) :
    Lifts (treeNode P layer tree z i x) (Gen.treeNode forwardHashes P layer tree z i x) :=
  lifts_th _ _ _

theorem lifts_forsNode (P : Bytes) (tree leaf c z i : ℕ) (x : Bytes) :
    Lifts (forsNode P tree leaf c z i x) (Gen.forsNode forwardHashes P tree leaf c z i x) :=
  lifts_th _ _ _

theorem lifts_forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) :
    Lifts (forsSign P S tree leaf indices) (Gen.forsSign forwardHashes P S tree leaf indices) :=
  (Lifts.foldlM (fun ⟨_, _⟩ ⟨_, c⟩ ↦
    (lifts_secrets _ _ _ _).bind fun _ ↦
      (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_forsNode P tree leaf c _ _ _) _).bind fun _ ↦
        (lifts_merkle (lifts_forsNode P tree leaf c) _ _).bind fun _ ↦ Lifts.of_pure _)
    _ _).bind fun ⟨_, _⟩ ↦ (lifts_th _ _ _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    Lifts (forsPkFromSig P tree leaf indices sig)
      (Gen.forsPkFromSig forwardHashes P tree leaf indices sig) :=
  (Lifts.mapM (fun ⟨⟨_, _⟩, c⟩ ↦
    (lifts_forsNode P tree leaf c _ _ _).bind fun _ ↦
      lifts_climb (lifts_forsNode P tree leaf c) _ _ _) _).bind fun _ ↦ lifts_th _ _ _

theorem lifts_digest (R P root m : Bytes) :
    Lifts (digest R P root m) (Gen.digest forwardHashes R P root m) :=
  (lifts_keccak256 _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_keygen (S : Bytes) (b : ℕ) :
    Lifts (keygen S b) (Gen.keygen forwardHashes S b) := by
  unfold keygen Gen.keygen
  refine (lifts_shake256 _ _).bind fun _ ↦
    (Lifts.mapM (fun _ ↦ lifts_wotsPk _ _ _ _ _) _).bind fun _ ↦
      (lifts_merkle (lifts_treeNode _ _ _) _ _).bind fun _ ↦
        Lifts.ite ((lifts_secrets _ _ _ _).bind fun _ ↦ ?_) ((Lifts.of_pure _).bind fun _ ↦ ?_)
  all_goals
    exact (Lifts.foldlM (fun _ ⟨_, _⟩ ↦ lifts_treeNode _ _ _ _ _ _) _ _).bind fun _ ↦
      Lifts.of_pure _

theorem lifts_randomizer (sk : SecretKey) (m : Bytes) : ∀ attempts R : ℕ,
    Lifts (randomizer sk m attempts R) (Gen.randomizer forwardHashes sk m attempts R)
  | 0, _ => Lifts.of_pure _
  | attempts + 1, R => by
    rw [randomizer, Gen.randomizer]
    exact (lifts_digest _ _ _ _).bind fun ⟨_, _⟩ ↦
      Lifts.ite (Lifts.of_pure _) (lifts_randomizer sk m attempts _)

theorem lifts_signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    Lifts (signLayer sk index layer M) (Gen.signLayer forwardHashes sk index layer M) := by
  unfold signLayer Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsSign _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => Lifts.ite
        ((Lifts.mapM (fun _ ↦ lifts_wotsPk _ _ _ _ _) _).bind fun _ ↦
          (lifts_merkle (lifts_treeNode _ _ _) _ _).bind fun _ ↦ Lifts.of_pure _)
        (Lifts.of_pure _)

theorem lifts_sign (sk : SecretKey) (m : Bytes) :
    Lifts (sign sk m) (Gen.sign forwardHashes sk m) := by
  unfold sign Gen.sign
  refine Lifts.ite (Lifts.of_pure _) ((lifts_keccak256 _).bind fun _ ↦
    (lifts_randomizer _ _ _ _).bind fun r ↦ ?_)
  rcases r with _ | ⟨R, index, indices⟩
  · exact Lifts.of_pure _
  · dsimp only
    rcases position index 0 with ⟨tree, leaf⟩
    exact (lifts_forsSign _ _ _ _ _).bind fun ⟨_, _⟩ ↦
      (lifts_signLayer _ _ _ _).bind fun r0 ↦
        match r0 with
        | none => Lifts.of_pure _
        | some (_, _) => (lifts_signLayer _ _ _ _).bind fun r1 ↦
            match r1 with
            | none => Lifts.of_pure _
            | some (_, _) => (lifts_signLayer _ _ _ _).bind fun r2 ↦
                match r2 with
                | none => Lifts.of_pure _
                | some (_, _) => Lifts.of_pure _

theorem lifts_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    Lifts (verifyLayer P index layer M sig)
      (Gen.verifyLayer forwardHashes P index layer M sig) := by
  unfold verifyLayer Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsPkFromSig _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => (lifts_climb (lifts_treeNode _ _ _) _ _ _).map _

theorem lifts_verify (pk m sig : Bytes) :
    Lifts (verify pk m sig) (Gen.verify forwardHashes pk m sig) := by
  unfold verify Gen.verify
  refine Lifts.ite (Lifts.of_pure _) ((lifts_digest _ _ _ _).bind fun ⟨index, indices⟩ ↦ ?_)
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  exact (lifts_forsPkFromSig _ _ _ _ _).bind fun _ ↦
    (lifts_verifyLayer _ _ _ _ _).bind fun r0 ↦
      match r0 with
      | none => Lifts.of_pure _
      | some _ => (lifts_verifyLayer _ _ _ _ _).bind fun r1 ↦
          match r1 with
          | none => Lifts.of_pure _
          | some _ => (lifts_verifyLayer _ _ _ _ _).bind fun r2 ↦
              match r2 with
              | none => Lifts.of_pure _
              | some _ => Lifts.of_pure _

end Scheme


def IsForward : RandomPermutationOracles.Domain → Prop
  | .inr (.forward _) => True
  | _ => False

theorem forward_shape {α : Type} (x : Perm α) (y : FwdComp α) (h : Lifts x y) :
    AllQueriesSatisfy x IsForward := by
  rw [← h]
  apply (allQueriesSatisfy_of_forall (fun _ => trivial) y).simulateQ
  intro t _
  exact (allQueriesSatisfy_query_iff _ _).mpr trivial

theorem keygen_only_forward (seed : Bytes) (b : Nat) :
    AllQueriesSatisfy (keygen seed b) IsForward :=
  forward_shape _ _ (lifts_keygen seed b)

theorem sign_only_forward (sk : SecretKey) (m : Bytes) :
    AllQueriesSatisfy (sign sk m) IsForward :=
  forward_shape _ _ (lifts_sign sk m)

theorem verify_only_forward (pk m sig : Bytes) :
    AllQueriesSatisfy (verify pk m sig) IsForward :=
  forward_shape _ _ (lifts_verify pk m sig)

end leanSphincs.Spec.ForwardQueries
