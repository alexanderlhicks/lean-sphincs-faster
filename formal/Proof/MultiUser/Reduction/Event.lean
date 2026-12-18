module

public import Proof.MultiUser.Reduction.Layout
public import Proof.MultiUser.Reduction.Game
public import Proof.MultiUser.Cover.Covered
public import Proof.MultiUser.Soundness.Events

@[expose] public section

/-!
# What a won game implies

The game with the keys of a table ends in a state of the simulator: the log of its answers
(`State D Rng`), and the values that were revealed, the cache of the random oracle, the hit flag
and the cost (`HState`). `Event r` is what a won game implies about this state, unless a guess at a
hidden value was right:

* an answer of the random oracle met a target: the flag is set;
* the first valid encoding of a WOTS+C key of a user is also the encoding of the key with another
  counter, or the first `n` bytes of the answer of the random oracle to an input with the user's
  parameter, at the address of the encodings of the key, with a payload of `n + 4` bytes (`EncColl`);
* the digest of the forgery is covered (`Covered r`): every input of its digest call was answered,
  no signature that the game gave for the request of the forgery has its randomizer, the user of
  the forgery was asked for at most `r` distinct messages, the index of the digest is in the kept
  part of the top tree, and the selections that the game opened at that index for the user cover
  the selection of the digest.

The event speaks about the state only, not about the table. `FirstValidT` and `NoEncClash` are
the same notions in a table: no encoding of a key of a user is the first valid encoding of the same
key of another user with the same parameter.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden Concrete

variable [Params] {N : ℕ}

/-! ## The encodings of a key -/

/-- The coordinate of the first `n` bytes of the encoding of a WOTS+C key of a user under a
counter. -/
abbrev encC (u : Fin N) (key : KeyAt) (c : Counter) : Coord N :=
  partC (ixNode u (.inl (.enc key c))) .lo

/-- The first `n` bytes of an encoding are `n` bytes wide. -/
theorem width_enc (u : Fin N) (key : KeyAt) (c : Counter) :
    width (ixNode u (.inl (.enc key c))) .lo = digestBits := rfl

/-- The revealed first `n` bytes of the encoding of a key of a user under a counter. -/
def encLo (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (key : KeyAt) (c : Counter) :
    Option Digest :=
  known (encC u key c)

/-- The first `n` bytes of the encoding of a key of a user under a counter, in a table. -/
def encLoT (T : Table N) (u : Fin N) (key : KeyAt) (c : Counter) : Digest :=
  T (encC u key c)

theorem encLoT_eq_lab (T : Table N) (u : Fin N) (key : KeyAt) (c : Counter) :
    encLoT T u key c = lab T u (.inl (.enc key c)) .lo :=
  (asDigest_self _).symm

theorem encC_inj {u u' : Fin N} {key key' : KeyAt} {c c' : Counter}
    (h : encC u key c = encC u' key' c') : u = u' ∧ key = key' ∧ c = c' := by
  simp only [encC, partC, ixNode, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq,
    HNode.enc.injEq] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2⟩

theorem paramC_ne_encC (u v : Fin N) (key : KeyAt) (c : Counter) : paramC u ≠ encC v key c := by
  simp [paramC, encC, partC, keysNode, ixNode]

/-- The address of the encodings of a key. -/
abbrev encAddr (key : KeyAt) : HashDomain := .encoding key.lay key.treeIx key.leafIx

/-! ## The first valid encoding -/

/-- The encoding of a key of a user under the counter `c` is revealed, its first `n` bytes `d` are
valid, and the encodings under smaller counters are revealed and not valid. -/
def FirstValid (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (key : KeyAt) (c : Counter)
    (d : Digest) : Prop :=
  encLo known u key c = some d ∧ validLo d ∧
    ∀ k < c.toNat, ∃ d' : Digest,
      encLo known u key (BitVec.ofNat counterBits k) = some d' ∧ ¬ validLo d'

/-- **A collision with a signed encoding.** The first valid encoding of a key of a user is also
the encoding with another counter, or the first `n` bytes of the answer of the random oracle to the
Keccak-256 input with the user's revealed parameter at the address of the encodings of the key and a
payload of `n + 4` bytes. -/
def EncColl (known : ∀ c : Coord N, Option (Val c)) (cache : Eager.Cache D Rng) : Prop :=
  ∃ (u : Fin N) (key : KeyAt) (c : Counter) (d : Digest), FirstValid known u key c d ∧
    ((∃ c' : Counter, c' ≠ c ∧ encLo known u key c' = some d) ∨
      ∃ (P : PublicParameter) (payload : HashInput) (y : Rng), payload.length = hashBytes + 4 ∧
        known (paramC u) = some P ∧
        cache (.inl (tweakableHashInput P (encAddr key) payload)) = some y ∧
        truncateHash y.1 = d)

/-- The counter `c` gives the first valid encoding of a key of a user, in a table. -/
def FirstValidT (T : Table N) (u : Fin N) (key : KeyAt) (c : Counter) : Prop :=
  validLo (encLoT T u key c) ∧ ∀ k < c.toNat, ¬ validLo (encLoT T u key (BitVec.ofNat counterBits k))

instance (T : Table N) (u : Fin N) (key : KeyAt) (c : Counter) : Decidable (FirstValidT T u key c) :=
  inferInstanceAs (Decidable (_ ∧ ∀ k < c.toNat, _))

/-- No encoding of a key of a user is the first valid encoding of the same key of another user with
the same parameter. Otherwise the signature of the one under this key would sign what the other
signs. -/
def NoEncClash (T : Table N) : Prop :=
  ∀ u v : Fin N, u ≠ v → param T u = param T v →
    ∀ (key : KeyAt) (c c' : Counter), FirstValidT T u key c →
      encLoT T v key c' ≠ encLoT T u key c

open Classical in
noncomputable instance (T : Table N) : Decidable (NoEncClash T) := Classical.propDecidable _

/-! ## The digest of the forgery -/

/-- The function that answers as a log does, `default` where the log has no answer. -/
def logFun (ℓ : D → Option Rng) : HashFun := fun x => (ℓ x).getD default

theorem logFun_of_some {ℓ : D → Option Rng} {x : D} {y : Rng} (h : ℓ x = some y) :
    logFun ℓ x = y := by
  unfold logFun
  rw [h]
  rfl

/-- **The digest of the forgery is covered.** Under the log `ℓ` of the answers: every input of the
digest call of the forgery was answered; no signature that the game gave for the request of the
forgery has its randomizer; the user of the forgery was asked for at most `r` distinct messages; the
index of the digest is in the kept part of the top tree; and the selections that the game opened at
that index, for the user of the forgery, cover the selection of the digest. -/
def Covered (r : ℕ) (pk : Fin N → PublicKey) (o : Outcome N) (ℓ : D → Option Rng) : Prop :=
  (∀ input ∈ logH (logFun ℓ) (messageDigest (pk o.1.1.1).parameter (pk o.1.1.1).root
      o.1.1.2.message o.1.1.2.signature.randomness), (ℓ input).isSome = true) ∧
    (¬ ∃ e ∈ o.2.signed, e.1 = (o.1.1.1, o.1.1.2.message) ∧
      ∃ sig, e.2 = some sig ∧ sig.randomness = o.1.1.2.signature.randomness) ∧
    o.2.requests o.1.1.1 ≤ r ∧
    Landed (digestIndex (digestOf (logFun ℓ) (pk o.1.1.1) o.1.1.2.message
      o.1.1.2.signature.randomness)) ∧
    Fors.Covers
      (o.2.opened.filterMap fun e =>
        if e.1 = o.1.1.1 ∧ e.2.1 = digestIndex (digestOf (logFun ℓ) (pk o.1.1.1)
          o.1.1.2.message o.1.1.2.signature.randomness) then some e.2.2 else none)
      (digestLeaves (digestOf (logFun ℓ) (pk o.1.1.1) o.1.1.2.message
        o.1.1.2.signature.randomness))

/-- The end state of the game with the keys of a table under the simulator: the public keys and
the outcome (if the game ran), the simulator's log and flag, and the hidden state (revealed values,
cache of the random oracle, hit flag, cost). -/
abbrev EndState (N : ℕ) :=
  (Option ((Fin N → PublicKey) × Outcome N) × State D Rng) × HState (Coord N) (Val (N := N)) D Rng

/-- **What a won game implies** with the request bound `r`, unless a guess at a hidden value was
right: the flag is set, a signed encoding has a collision, or the digest of the forgery is
covered. -/
def Event (r : ℕ) (w : EndState N) : Prop :=
  w.1.2.flag = true ∨ EncColl w.2.known w.2.base ∨
    ∃ pk o, w.1.1 = some (pk, o) ∧ Covered r pk o w.1.2.log

open Classical in
noncomputable instance (r : ℕ) : DecidablePred (Event (N := N) r) :=
  fun _ => Classical.propDecidable _

end leanSphincs.MultiUser.Core

end
