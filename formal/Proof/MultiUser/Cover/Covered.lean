module

public import Proof.MultiUser.Infrastructure.Average

@[expose] public section

/-!
# Covered digests

A signature opens the selection of its digest in one instance of the few-time signature. A later
digest that falls on the same instance is *covered* when everything it selects was opened before:
its opening can then be assembled from signatures, without any secret.

`coveredFraction` is the probability `Y` that a uniform digest is covered by given signatures of
one key. An adversary that sees the signatures of `N` keys attacks the key with the largest `Y`,
so the quantity that enters the security of `N` users is `coverMax`, the expectation of
`max_u Y_u`.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser

/-- A FORS selection is covered by opened ones: in every tree its leaf was opened. -/
def Fors.Covers {k a : ℕ} (opened : List (Fin k → Fin (2 ^ a))) (selected : Fin k → Fin (2 ^ a)) :
    Prop :=
  ∀ κ, ∃ s ∈ opened, s κ = selected κ

namespace Cover

variable {S : Type} [Fintype S] (covers : List S → S → Prop)

/-- The selections that the signatures opened in instance `i`. -/
def openedAt {I : Type} [DecidableEq I] (signatures : List (I × S)) (i : I) : List S :=
  (signatures.filter fun signature => signature.1 = i).map Prod.snd

open Classical in
/-- `Y`: the probability that a uniform digest, an index of `h` bits and a selection, falls on one
of the `2^b` kept instances and is covered there by the signatures. -/
noncomputable def coveredFraction (h b : ℕ) (signatures : List (Fin (2 ^ b) × S)) : ℝ≥0∞ :=
  (Finset.univ.filter fun digest : Fin (2 ^ b) × S =>
    covers (openedAt signatures digest.1) digest.2).card / (2 ^ h * Fintype.card S)

/-- `E[max_u Y_u]` for `N` keys with `r` signatures each, the digests of the signatures being
independent and uniform over the kept instances and the selections. -/
noncomputable def coverMax (h b N r : ℕ) : ℝ≥0∞ :=
  average fun digests : Fin N → Fin r → Fin (2 ^ b) × S =>
    ⨆ user, coveredFraction covers h b (List.ofFn (digests user))

end Cover

end leanSphincs.MultiUser

end
