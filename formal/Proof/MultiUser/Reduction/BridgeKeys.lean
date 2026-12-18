module

public import Proof.MultiUser.Reduction.BridgePlay

@[expose] public section

/-!
# The keys of the two games

The model draws the seeds of the `N` users one after the other (`Fin.mOfFn`); the expectation of a
function of the seeds is its average over all families of seeds (`expectedValue_mOfFn_sample`).
Key generation from a seed returns, as public key, the public key of its secret key
(`keygenFromSeed_eq_map`), so the keys of all users from their seeds do too
(`publicKey_of_mem_support_keys`). The scheme's `sequenceFin` is `Fin.mOfFn`
(`sequenceFin_eq_mOfFn`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser leanSphincs.MultiUser.Cover RandomOracleModel

variable [Params]

/-- The scheme's `sequenceFin` runs the computations in index order, as `Fin.mOfFn`. -/
theorem sequenceFin_eq_mOfFn {m : Type → Type} [Monad m] {α : Type} :
    ∀ (n : ℕ) (f : Fin n → m α), Concrete.sequenceFin f = Fin.mOfFn n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.mOfFn_succ, ← sequenceFin_eq_mOfFn n]
    rfl

/-- The mean over the functions on `Fin (n + 1)`: first the value at `0`, then the rest. -/
theorem average_fin_succ {α : Type} [Fintype α] {n : ℕ} (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    average G = average fun a : α => average fun g : Fin n → α => G (Fin.cons a g) := by
  rw [← average_equiv (Fin.consEquiv fun _ => α) G, average_prod]
  rfl

/-- **The seeds of the users.** A function of `N` seeds drawn one after the other has, as
expectation, its average over all families of seeds. -/
theorem expectedValue_mOfFn_sample :
    ∀ (n : ℕ) (G : (Fin n → MasterSeed) → ℝ≥0∞),
      expectedValue (Fin.mOfFn n fun _ => sampleMasterSeed) G = average G
  | 0, G => by
    have h : G = fun _ => G Fin.elim0 := funext fun g => congrArg G (funext fun i => i.elim0)
    rw [Fin.mOfFn_zero, expectedValue_pure, h, average_const]
  | n + 1, G => by
    rw [Fin.mOfFn_succ, expectedValue_bind, average_fin_succ]
    unfold sampleMasterSeed
    let _ := SampleableType.ofFintype MasterSeed
    rw [expectedValue_uniformSample]
    refine congrArg average (funext fun a => ?_)
    rw [expectedValue_bind, ← expectedValue_mOfFn_sample n]
    exact congrArg (expectedValue _) (funext fun rest => expectedValue_pure _ _)

/-- The public key that key generation returns is the public key of its secret key. -/
theorem keygenFromSeed_eq_map {m : Type → Type} [Monad m] [LawfulMonad m]
    [HasQuery HashSpec m] [HasQuery ShakeCallSpec m] (seed : MasterSeed) :
    Seeded.keygenFromSeed (m := m) seed =
      (fun k : PublicKey × Seeded.SecretKey => (pkOfSecret k.2, k.2)) <$>
        Seeded.keygenFromSeed seed := by
  simp [Seeded.keygenFromSeed, pkOfSecret]

/-- The keys of the users from their seeds: every public key is the public key of its secret
key. -/
theorem publicKey_of_mem_support_keys {N : ℕ} (seeds : Fin N → MasterSeed)
    (c : Eager.Cache D Rng)
    (w : (Fin N → PublicKey × Seeded.SecretKey) × Eager.Cache D Rng)
    (hw : w ∈ support ((simulateQ (impl D Rng) (Fin.mOfFn N fun u =>
      simulateQ uHash (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _))).run c))
    (u : Fin N) : (w.1 u).1 = pkOfSecret (w.1 u).2 := by
  have h : (Fin.mOfFn N fun u =>
      simulateQ uHash (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _)) =
      (fun ks u => (pkOfSecret (ks u).2, (ks u).2)) <$> Fin.mOfFn N fun u =>
        simulateQ uHash (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _) := by
    conv_lhs => rw [show (fun u => simulateQ uHash
        (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _)) = fun u =>
        (fun k : PublicKey × Seeded.SecretKey => (pkOfSecret k.2, k.2)) <$> simulateQ uHash
          (Seeded.keygenFromSeed (seeds u) : OracleComp SchemeHashSpec _) from
        funext fun u => by rw [← simulateQ_map, ← keygenFromSeed_eq_map]]
    exact mOfFn_map _ N _
  rw [h, simulateQ_map, StateT.run_map, support_map] at hw
  obtain ⟨z, -, rfl⟩ := hw
  rfl

end leanSphincs.MultiUser.Core

end
