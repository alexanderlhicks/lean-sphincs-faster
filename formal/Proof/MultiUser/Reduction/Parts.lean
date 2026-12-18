module

public import Proof.Seed.Keys
public import Proof.Seed.Slots
public import Proof.Scheme.Code
public import Mathlib.Tactic.DeriveFintype
public import Proof.MultiUser.Unified.Oracle

@[expose] public section

/-!
# The parts of an answer of the unified oracle

An answer of the unified oracle is a pair `y : HashOutput × ShakeOutput` (`Rng`). The hidden table
stores the answer of a node as parts, one per `Tag`; how wide each part is depends only on the kind of
the node (`kindWidth`), and the parts a node does not have are `BitVec 0`:

* a Keccak-256 node (`Kind.keccak`): `lo`, the first `n` bytes of `y.1` (`truncateHash y.1`), `hi`, the
  other bytes of `y.1`, and `wide`, all of `y.2`;
* a SHAKE256 derivation of secrets (`Kind.secrets`): `narrow`, all of `y.1`, and `sec j`, bytes
  `n j .. n j + n - 1` of `y.2` (`secretOf j y.2`), for every `j < shakeSlots`;
* the key derivation (`Kind.keys`): `narrow`, all of `y.1`, `param`, `prf` and `tail`, the parts
  `keyParameter`, `keyPrf` and `keyRest` of `y.2`.
-/

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security.SeedModel

variable [Params]

/-- The name of a part of an answer. -/
inductive Tag where
  /-- The first `n` bytes of the Keccak-256 component. -/
  | lo
  /-- The other bytes of the Keccak-256 component. -/
  | hi
  /-- The whole SHAKE256 component (of a Keccak-256 node). -/
  | wide
  /-- The whole Keccak-256 component (of a SHAKE256 node). -/
  | narrow
  /-- Bytes `n j .. n j + n - 1` of the SHAKE256 component. -/
  | sec (j : Fin shakeSlots)
  /-- `P`, the first `n` bytes of the SHAKE256 component of the key derivation. -/
  | param
  /-- `SK.prf`, its next 32 bytes. -/
  | prf
  /-- The rest of the SHAKE256 component of the key derivation. -/
  | tail
deriving DecidableEq, Fintype

/-- The kind of a node: what its input is and which parts of its answer it has. -/
inductive Kind where
  /-- A Keccak-256 input. -/
  | keccak
  /-- A SHAKE256 derivation of secrets from the seed. -/
  | secrets
  /-- The SHAKE256 key derivation from the seed. -/
  | keys
deriving DecidableEq

/-- The width in bits of a part of the answer of a node of a kind; `0` for the parts it does not
have. -/
def kindWidth : Kind → Tag → ℕ
  | .keccak, .lo => digestBits
  | .keccak, .hi => hashOutputBits - digestBits
  | .keccak, .wide => shakeOutputBits
  | .secrets, .narrow => hashOutputBits
  | .secrets, .sec _ => digestBits
  | .keys, .narrow => hashOutputBits
  | .keys, .param => digestBits
  | .keys, .prf => hashOutputBits
  | .keys, .tail => keyRestBits
  | _, _ => 0

/-! ## A part of width zero carries nothing -/

theorem bitVec_zero_eq (x y : BitVec 0) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp only [pow_zero] at hx hy
  omega

/-! ## The parts of an answer, by kind -/

/-- The first `n` bytes of a hash output and the others make the hash output. -/
noncomputable def loHiEquiv : HashOutput ≃ Digest × BitVec (hashOutputBits - digestBits) :=
  splitHashOutputEquiv digestBits digestBits_le_output

theorem loHiEquiv_apply (output : HashOutput) :
    loHiEquiv output = (truncateHash output,
      output.extractLsb' digestBits (hashOutputBits - digestBits)) := rfl

@[simp] theorem truncateHash_loHiEquiv_symm (lo : Digest) (hi : BitVec (hashOutputBits - digestBits)) :
    truncateHash (loHiEquiv.symm (lo, hi)) = lo := by
  have h := loHiEquiv.apply_symm_apply (lo, hi)
  rw [loHiEquiv_apply] at h
  exact congrArg Prod.fst h

/-- The parts of an answer to a Keccak-256 node. -/
def keccakParts (y : Rng) : ∀ t, BitVec (kindWidth .keccak t)
  | .lo => truncateHash y.1
  | .hi => y.1.extractLsb' digestBits (hashOutputBits - digestBits)
  | .wide => y.2
  | .narrow => 0
  | .sec _ => 0
  | .param => 0
  | .prf => 0
  | .tail => 0

/-- The parts of an answer to a SHAKE256 derivation of secrets. -/
def secretsParts (y : Rng) : ∀ t, BitVec (kindWidth .secrets t)
  | .narrow => y.1
  | .sec j => secretOf j.val y.2
  | .lo => 0
  | .hi => 0
  | .wide => 0
  | .param => 0
  | .prf => 0
  | .tail => 0

/-- The parts of an answer to the key derivation. -/
def keysParts (y : Rng) : ∀ t, BitVec (kindWidth .keys t)
  | .narrow => y.1
  | .param => keyParameter y.2
  | .prf => keyPrf y.2
  | .tail => keyRest y.2
  | .lo => 0
  | .hi => 0
  | .wide => 0
  | .sec _ => 0

theorem keysAnswer_parts (output : ShakeOutput) :
    keysAnswer (keyParameter output) (keyPrf output) (keyRest output) = output := by
  obtain ⟨t, ht⟩ := keysAnswer_bijective.2 output
  simp only at ht
  rw [← ht, keyParameter_keysAnswer, keyPrf_keysAnswer, keyRest_keysAnswer]

theorem joinSlots_secretOf (output : ShakeOutput) :
    joinSlots (fun j : Fin shakeSlots => secretOf j.val output) = output := by
  have h : (fun j : Fin shakeSlots => secretOf j.val output) = slotEquiv output :=
    funext fun j => secretOf_eq j.isLt output
  rw [h, joinSlots_slotEquiv]

/-- An answer of the unified oracle is the parts of a node of a kind. -/
noncomputable def kindEquiv : (k : Kind) → (∀ t, BitVec (kindWidth k t)) ≃ Rng
  | .keccak =>
    { toFun := fun f => (loHiEquiv.symm (f .lo, f .hi), f .wide)
      invFun := keccakParts
      left_inv := fun f => by
        funext t
        cases t
        · exact truncateHash_loHiEquiv_symm _ _
        · have h := loHiEquiv.apply_symm_apply (f .lo, f .hi)
          rw [loHiEquiv_apply] at h
          exact congrArg Prod.snd h
        · rfl
        all_goals exact bitVec_zero_eq _ _
      right_inv := fun y => by
        refine Prod.ext ?_ rfl
        change loHiEquiv.symm (loHiEquiv y.1) = y.1
        exact loHiEquiv.symm_apply_apply y.1 }
  | .secrets =>
    { toFun := fun f => (f .narrow, joinSlots fun j => f (.sec j))
      invFun := secretsParts
      left_inv := fun f => by
        funext t
        cases t
        case narrow => rfl
        case sec j => exact secretOf_joinSlots j.isLt _
        all_goals exact bitVec_zero_eq _ _
      right_inv := fun y => Prod.ext rfl (joinSlots_secretOf y.2) }
  | .keys =>
    { toFun := fun f => (f .narrow, keysAnswer (f .param) (f .prf) (f .tail))
      invFun := keysParts
      left_inv := fun f => by
        funext t
        cases t
        case narrow => rfl
        case param => exact keyParameter_keysAnswer _ _ _
        case prf => exact keyPrf_keysAnswer _ _ _
        case tail => exact keyRest_keysAnswer _ _ _
        all_goals exact bitVec_zero_eq _ _
      right_inv := fun y => Prod.ext rfl (keysAnswer_parts y.2) }

theorem kindEquiv_symm (k : Kind) (y : Rng) :
    (kindEquiv k).symm y = match k with
      | .keccak => keccakParts y
      | .secrets => secretsParts y
      | .keys => keysParts y := by
  cases k <;> rfl

/-! ## What the scheme reads of an answer -/

/-- A part of `n` bytes as a hash value. -/
def asDigest {w : ℕ} (x : BitVec w) : Digest := BitVec.ofNat digestBits x.toNat

theorem asDigest_self (x : Digest) : asDigest x = x := by
  unfold asDigest
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem asDigest_injective {w : ℕ} (hw : w ≤ digestBits) {x y : BitVec w}
    (h : asDigest x = asDigest y) : x = y := by
  have hlt : ∀ z : BitVec w, z.toNat < 2 ^ digestBits := fun z =>
    z.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw)
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [asDigest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _)] at this
  exact this

/-- The first `n` bytes of the Keccak-256 component of an answer to a Keccak-256 node: its `lo`
part. -/
theorem truncateHash_kindEquiv (k : Kind) (hk : k = .keccak) (f : ∀ t, BitVec (kindWidth k t)) :
    truncateHash (kindEquiv k f).1 = asDigest (f .lo) := by
  subst hk
  exact (truncateHash_loHiEquiv_symm _ _).trans (asDigest_self _).symm

/-- The SHAKE256 component of an answer to a Keccak-256 node: its `wide` part. -/
theorem snd_kindEquiv_keccak (f : ∀ t, BitVec (kindWidth .keccak t)) :
    (kindEquiv .keccak f).2 = f .wide := rfl

/-- Secret `j` of the SHAKE256 component of an answer to a derivation of secrets: its `sec j`
part. -/
theorem secretOf_kindEquiv (k : Kind) (hk : k = .secrets) (f : ∀ t, BitVec (kindWidth k t))
    (j : Fin shakeSlots) : secretOf j.val (kindEquiv k f).2 = asDigest (f (.sec j)) := by
  subst hk
  exact (secretOf_joinSlots j.isLt _).trans (asDigest_self _).symm

/-- `P` of an answer to the key derivation: its `param` part. -/
theorem keyParameter_kindEquiv (k : Kind) (hk : k = .keys) (f : ∀ t, BitVec (kindWidth k t)) :
    keyParameter (kindEquiv k f).2 = asDigest (f .param) := by
  subst hk
  exact (keyParameter_keysAnswer _ _ _).trans (asDigest_self _).symm

/-- `SK.prf` of an answer to the key derivation: its `prf` part. -/
theorem keyPrf_kindEquiv (f : ∀ t, BitVec (kindWidth .keys t)) :
    keyPrf (kindEquiv .keys f).2 = f .prf :=
  keyPrf_keysAnswer _ _ _

/-! ## The digits of the first `n` bytes -/

/-- The WOTS+C digits of a hash value: the base-`w` digits of its bytes read as a big-endian
number, the most significant first. -/
def digitsOfLo (d : Digest) : Encoding := fun i =>
  ⟨(Completeness.reverseBytes d).toNat / chainLength ^ (numChains - 1 - i.val) % chainLength,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem numChains_mul_winternitzBits_eq : numChains * winternitzBits = digestBits := by
  rw [numChains_eq, winternitzBits_eq, digestBits_eq]

/-- **The digits of an output are those of its first `n` bytes.** -/
theorem outputEncoding_eq_digitsOfLo (y : HashOutput) :
    TargetSum.outputEncoding y = digitsOfLo (truncateHash y) := by
  funext i
  apply Fin.ext
  rw [Completeness.outputEncoding_val, numChains_mul_winternitzBits_eq]
  show _ = (Completeness.reverseBytes (truncateHash y)).toNat / _ % _
  rw [← Completeness.truncateHashBE_eq]
  have hn := hashBytes_eq
  have hlt : TargetSum.outputValue y / 2 ^ (256 - digestBits) < 2 ^ digestBits := by
    rw [Completeness.two_pow_sub_digestBits, Nat.div_lt_iff_lt_mul (by positivity),
      Completeness.two_pow_digestBits_eq,
      ← pow_add, show hashBytes + (32 - hashBytes) = 32 by omega]
    exact Completeness.outputValue_lt y
  rw [truncateHashBE, BitVec.toNat_ofNat, show hashOutputBits = 256 from rfl, Nat.mod_eq_of_lt hlt]

/-- A hash value whose digits form a codeword. -/
def validLo (d : Digest) : Prop := TargetSum.Valid (digitsOfLo d)

instance : DecidablePred validLo := fun _ => inferInstanceAs (Decidable (TargetSum.Valid _))

/-- The hash values whose digits form a codeword. -/
def validSet : Finset Digest := Finset.univ.filter validLo

theorem mem_validSet {d : Digest} : d ∈ validSet ↔ validLo d := by
  simp [validSet]

/-- An output decodes exactly when its first `n` bytes are valid, to their digits. -/
theorem decodeOutput_eq (y : HashOutput) :
    TargetSum.decodeOutput y =
      if validLo (truncateHash y) then some (digitsOfLo (truncateHash y)) else none := by
  unfold TargetSum.decodeOutput validLo
  rw [outputEncoding_eq_digitsOfLo]
  rfl

/-- The digits of the hash value of an output that decodes to a codeword are that codeword. -/
theorem validLo_of_decode {y : HashOutput} {x : Encoding} (h : TargetSum.decodeOutput y = some x) :
    validLo (truncateHash y) ∧ digitsOfLo (truncateHash y) = x := by
  rw [decodeOutput_eq] at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · simp at h

/-- Some hash value is valid: the code has a codeword. -/
theorem validSet_nonempty : validSet.Nonempty := by
  have hcount := Completeness.two_pow_le_codeCount
  have hpos : 0 < Completeness.codeCount targetSum := lt_of_lt_of_le (Nat.two_pow_pos _) hcount
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hvalid : TargetSum.Valid x := (Finset.mem_filter.mp hx).2
  have hdec := Completeness.decodeOutput_outputOf x hvalid (r := 0) (Nat.two_pow_pos _)
  exact ⟨_, mem_validSet.mpr (validLo_of_decode hdec).1⟩

end leanSphincs.MultiUser.Core

end
