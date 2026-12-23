module

public import Audit.Pinda3cf13.Spec
public import Scheme.Spec
public import Proof.Spec.BridgeKeygen
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The specification is the pinned upstream one

`Audit/Pinda3cf13/` holds the scheme's three files as upstream commit `da3cf13` has them, the
160-bit specification that upstream's `audit/audit-scope.md` scopes. (The audit of `28e21de` covered
the earlier 143-bit parameters.) The theorems
below show that the specification of this tree computes exactly what the pinned one computes, query by
query: key generation, signing, verification and the scheme of each profile. The audited secret key is
a structure of its own with the same fields (`StatementsCheck.lean` prints both), carried over by
`SecretKey.current`.
-/

open OracleComp

namespace leanSphincs.Auditda3cf13

/-! ### The sponges -/

namespace Keccak

variable {m : Type → Type} [Monad m] (π : Model.KeccakState → m Model.KeccakState)

theorem absorbWith_eq (first : UInt8) (blocks : ℕ) (state : Model.KeccakState) (data : List UInt8) :
    absorbWith π first blocks state data = leanSphincs.Keccak.absorbWith π first blocks state data := by
  induction blocks generalizing state data with
  | zero => rfl
  | succ blocks ih =>
    simp only [absorbWith, leanSphincs.Keccak.absorbWith, ih]
    rfl

theorem squeezeWith_eq (more : ℕ) (state : Model.KeccakState) :
    squeezeWith π more state = leanSphincs.Keccak.squeezeWith π more state := by
  induction more generalizing state with
  | zero => rfl
  | succ more ih =>
    simp only [squeezeWith, leanSphincs.Keccak.squeezeWith, ih]
    rfl

theorem keccak256With_eq : keccak256With π = leanSphincs.Keccak.keccak256With π := by
  funext data
  simp only [keccak256With, leanSphincs.Keccak.keccak256With, absorbWith_eq]
  rfl

theorem shake256With_eq : shake256With π = leanSphincs.Keccak.shake256With π := by
  funext data length
  simp only [shake256With, leanSphincs.Keccak.shake256With, leanSphincs.Keccak.readPrefix_eq,
    absorbWith_eq, squeezeWith_eq]
  rfl

end Keccak

namespace Spec

theorem keccak256_eq : keccak256 = leanSphincs.Spec.keccak256 := by
  funext data
  simp only [keccak256, leanSphincs.Spec.keccak256, Keccak.keccak256With_eq]
  rfl

theorem shake256_eq : shake256 = leanSphincs.Spec.shake256 := by
  funext data length
  simp only [shake256, leanSphincs.Spec.shake256, Keccak.shake256With_eq]

/-! ### Keys -/

/-- The audited secret key, as this tree's secret key: the same fields, in the same order. -/
def SecretKey.current (sk : SecretKey) : leanSphincs.Spec.SecretKey :=
  ⟨sk.S, sk.P, sk.prf, sk.root, sk.b, sk.kept, sk.surrogates⟩

def Profile.current : Profile → leanSphincs.Spec.Profile
  | .standard => .standard
  | .automated => .automated

theorem Profile.b_current (p : Profile) : p.current.b = p.b := by
  cases p <;> rfl

/-! ### The algorithms -/

theorem chunks_eq (xs : Bytes) (n : ℕ) : chunks xs n = leanSphincs.Spec.chunks xs n := by
  match xs, n with
  | [], n => simp [chunks, leanSphincs.Spec.chunks, List.toChunks]
  | x :: tail, 0 => simp [chunks, leanSphincs.Spec.chunks, List.toChunks]
  | x :: tail, n + 1 =>
    have h := leanSphincs.Spec.toChunks_eq_cons (n + 1) (Nat.succ_pos n) (x :: tail) (by simp)
    have ih := chunks_eq (tail.drop n) (n + 1)
    simp only [chunks] at ih ⊢
    rw [h, leanSphincs.Spec.chunks]
    simp only [List.take_succ_cons, List.drop_succ_cons, ih]
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem merkle_eq (node : ℕ → ℕ → Bytes → Perm Bytes) (height : ℕ) (leaves : List Bytes) :
    merkle node height leaves = leanSphincs.Spec.merkle node height leaves := by
  induction height with
  | zero => rfl
  | succ height ih => rw [merkle, leanSphincs.Spec.merkle, leanSphincs.Spec.Gen.merkle, ← leanSphincs.Spec.merkle, ih]

theorem th_eq : th = leanSphincs.Spec.th := by
  funext P address x
  simp only [th, leanSphincs.Spec.th, leanSphincs.Spec.Gen.th, keccak256_eq]
  rfl

theorem wotsCounter_eq (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) (attempts c : ℕ) :
    wotsCounter P layer tree leaf M attempts c = leanSphincs.Spec.wotsCounter P layer tree leaf M attempts c := by
  induction attempts generalizing c with
  | zero => rfl
  | succ attempts ih =>
    rw [wotsCounter, leanSphincs.Spec.wotsCounter, leanSphincs.Spec.Gen.wotsCounter, ← leanSphincs.Spec.wotsCounter]
    simp only [digits, keccak256_eq, ih]
    rfl

theorem randomizer_eq (sk : SecretKey) (m : Bytes) (attempts R : ℕ) :
    randomizer sk m attempts R = leanSphincs.Spec.randomizer sk.current m attempts R := by
  induction attempts generalizing R with
  | zero => rfl
  | succ attempts ih =>
    rw [randomizer, leanSphincs.Spec.randomizer, leanSphincs.Spec.Gen.randomizer, ← leanSphincs.Spec.randomizer]
    simp only [digest, keccak256_eq, ih]
    rfl

theorem chain_eq : chain = leanSphincs.Spec.chain := by
  funext P layer tree leaf i value start stop
  simp only [chain, leanSphincs.Spec.chain, leanSphincs.Spec.Gen.chain, th_eq]
  rfl

theorem secrets_eq : secrets = leanSphincs.Spec.secrets := by
  funext P S count address
  simp only [secrets, leanSphincs.Spec.secrets, leanSphincs.Spec.Gen.secrets, shake256_eq, chunks_eq]
  rfl

theorem treeNode_eq : treeNode = leanSphincs.Spec.treeNode := by
  funext P layer tree z i x
  simp only [treeNode, leanSphincs.Spec.treeNode, leanSphincs.Spec.Gen.treeNode, th_eq]
  rfl

theorem forsNode_eq : forsNode = leanSphincs.Spec.forsNode := by
  funext P tree leaf c z i x
  simp only [forsNode, leanSphincs.Spec.forsNode, leanSphincs.Spec.Gen.forsNode, th_eq]
  rfl

theorem wotsSecrets_eq : wotsSecrets = leanSphincs.Spec.wotsSecrets := by
  funext P S layer tree leaf
  simp only [wotsSecrets, leanSphincs.Spec.wotsSecrets, leanSphincs.Spec.Gen.wotsSecrets, secrets_eq]
  rfl

theorem wotsPk_eq : wotsPk = leanSphincs.Spec.wotsPk := by
  funext P S layer tree leaf
  simp only [wotsPk, leanSphincs.Spec.wotsPk, leanSphincs.Spec.Gen.wotsPk, wotsSecrets_eq, chain_eq, th_eq]
  rfl

theorem keygen_eq (S : Bytes) (b : ℕ) :
    (fun r ↦ (r.1, r.2.current)) <$> keygen S b = leanSphincs.Spec.keygen S b := by
  simp only [keygen, leanSphincs.Spec.keygen, leanSphincs.Spec.Gen.keygen, shake256_eq, wotsPk_eq, merkle_eq,
    treeNode_eq, secrets_eq]
  by_cases hb : b < 20 <;>
    simp only [hb, ↓reduceIte, map_bind, map_pure, SecretKey.current] <;> rfl

theorem wotsSign_eq : wotsSign = leanSphincs.Spec.wotsSign := by
  funext P S layer tree leaf M
  simp only [wotsSign, leanSphincs.Spec.wotsSign, leanSphincs.Spec.Gen.wotsSign, wotsCounter_eq,
    wotsSecrets_eq, chain_eq]
  rfl

theorem forsSign_eq : forsSign = leanSphincs.Spec.forsSign := by
  funext P S tree leaf indices
  simp only [forsSign, leanSphincs.Spec.forsSign, leanSphincs.Spec.Gen.forsSign, forsNode_eq, secrets_eq,
    merkle_eq, th_eq]
  rfl

theorem signLayer_eq (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    signLayer sk index layer M = leanSphincs.Spec.signLayer sk.current index layer M := by
  simp only [signLayer, leanSphincs.Spec.signLayer, leanSphincs.Spec.Gen.signLayer, wotsSign_eq, wotsPk_eq,
    merkle_eq, treeNode_eq]
  rfl

theorem sign_eq (sk : SecretKey) (m : Bytes) : sign sk m = leanSphincs.Spec.sign sk.current m := by
  simp only [sign, leanSphincs.Spec.sign, leanSphincs.Spec.Gen.sign, keccak256_eq, randomizer_eq, forsSign_eq,
    signLayer_eq]
  rfl

theorem verify_eq : verify = leanSphincs.Spec.verify := by
  funext pk m sig
  simp only [verify, leanSphincs.Spec.verify, leanSphincs.Spec.Gen.verify, digest, keccak256_eq, forsPkFromSig,
    verifyLayer, wotsPkFromSig, digits, chain, climb, th_eq, chunks_eq, treeNode, forsNode]
  rfl

end Spec

end leanSphincs.Auditda3cf13
