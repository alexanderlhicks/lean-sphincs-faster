module

public import Proof.MultiUser.Soundness.WotsCases

@[expose] public section

/-!
# A forgery breaks a hash of the key, or is covered

`forgery_breaks_or_covered`: let the key of `seed` be generated under `H`, let `signed` list
signatures that the signer returned under `H`, and let a message and signature that are not listed
verify under `H`. Then the verifier's queries under `H` (`logH`) break a hash of the key
(`Breaks`), or the forgery's message was not signed under its randomizer, its digest index lands in
the kept part of the top tree, and its FORS selection is covered by the selections that the listed
signatures opened at that index (`MultiUser.Fors.Covers`).

The proof reads the single-user classification (`accepted_full_classification'`) under the
Keccak-256 answers and the SHAKE256 table of `H` (`Bridge.lean`). A tree hit, a WOTS+C exception
and a FORS exception are breaks (`Cases.lean`, `WotsCases.lean`). A canonical opening of a message
signed under the forgery's randomizer is the listed signature (`canonical_of_signed`,
`canonicalOpening_unique`); otherwise its FORS selection is covered, or the verifier queried a FORS
secret that no listed signature opens (`hiddenSecret`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

variable [Params]

open Concrete Security SignatureWitness PrunedGraph

set_option linter.style.haveILetI false

variable {H : HashFun} {seed : MasterSeed} {signed : List (Message × Signature)}

/-- The digest index of a listed signature is the index of its verification. -/
theorem signedDigest_fst (e : Message × Signature) :
    (signedDigest H (publicKeyOf H seed) e).1 =
      index (keccakOf H) (publicKeyOf H seed) e.1 e.2 := by
  simp only [signedDigest, digestOf_signature]
  rfl

/-- A listed signature is the canonical opening of its message, with its own counters and the
chosen words. -/
theorem canonical_of_signed (hsigned : Signed H seed signed) {e : Message × Signature}
    (he : e ∈ signed) :
    letI : ShakeTable := tableOf H
    CanonicalOpening (keccakOf H) (publicKeyOf H seed) seed e.1 e.2
      (fun lay => (e.2.layers lay).counter)
      (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed
        (index (keccakOf H) (publicKeyOf H seed) e.1 e.2)) := by
  letI : ShakeTable := tableOf H
  have hsign := hsigned e he
  rw [evalH_sign] at hsign
  obtain ⟨hland, hfors, hlayers⟩ :=
    Completeness.sign_spec (keccakOf H) (secretKeyOf H seed) e.1 hsign
  have hparam : (publicKeyOf H seed).parameter = (secretKeyOf H seed).parameter := by
    rw [publicKeyOf_eq]
  have hdigest : verificationDigest (keccakOf H) (publicKeyOf H seed) e.1 e.2 =
      Completeness.digestValue (keccakOf H) (secretKeyOf H seed) e.1 e.2.randomness := by
    simp only [verificationDigest, publicKeyOf_eq]
    rfl
  have hindex : index (keccakOf H) (publicKeyOf H seed) e.1 e.2 =
      digestIndex (Completeness.digestValue (keccakOf H) (secretKeyOf H seed) e.1
        e.2.randomness) := by
    rw [index, hdigest]
  rw [← hindex] at hland hlayers
  rw [← hdigest] at hfors
  refine ⟨hland, fun lay => ⟨rfl, ?_, ?_⟩, ?_⟩
  · obtain ⟨word, hcert, hvalues, -⟩ := reference_of_signLayer (keccakOf H) (secretKeyOf H seed)
      (keptCorrect_secretKeyOf H seed) _ hland lay _ (hlayers lay)
    unfold ReferenceCertificate at hcert
    rw [← hparam, secretKeyOf_seed] at hcert hvalues
    have hchosen := encode_of_signed hsigned he (index (keccakOf H) (publicKeyOf H seed) e.1 e.2)
      lay (by rw [signedDigest_fst])
    have hword : word = chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed
        (index (keccakOf H) (publicKeyOf H seed) e.1 e.2) lay :=
      Option.some.inj (hcert.symm.trans hchosen)
    rw [hvalues, hword]
  · obtain ⟨_, -, -, hpath⟩ := reference_of_signLayer (keccakOf H) (secretKeyOf H seed)
      (keptCorrect_secretKeyOf H seed) _ hland lay _ (hlayers lay)
    rw [← hparam, secretKeyOf_seed] at hpath
    exact hpath
  · intro κ
    have hκ := congrFun hfors κ
    simp only [Seeded.forsOpen, Completeness.eval_sequenceFin, Completeness.eval_treeOpen] at hκ
    rw [← hparam, secretKeyOf_seed] at hκ
    refine ⟨?_, ?_⟩
    · rw [hκ]
      rfl
    · rw [hκ]
      rfl

/-- **A forgery breaks a hash of the key, or is covered.** Let the key of `seed` be generated under
`H`, let the listed signatures be the signer's under `H`, and let a message with a signature that
is not listed verify under `H`. Then the verifier's queries under `H` break a hash of the key, or
the message was not listed with the signature's randomizer, the digest index lands in the kept part
of the top tree, and the FORS selection of the digest is covered by the selections that the listed
signatures opened at that index. -/
theorem forgery_breaks_or_covered (hsigned : Signed H seed signed)
    (hb : 0 < keptHeight topLayer) (message : Message) (signature : Signature)
    (hverify : evalH H (Concrete.verify (publicKeyOf H seed) message signature) = true)
    (hfresh : ¬∃ e ∈ signed, e.1 = message ∧ e.2 = signature) :
    Breaks H seed signed (logH H (Concrete.verify (publicKeyOf H seed) message signature)) ∨
      ((¬∃ e ∈ signed, e.1 = message ∧ e.2.randomness = signature.randomness) ∧
        Landed (digestIndex (digestOf H (publicKeyOf H seed) message signature.randomness)) ∧
        MultiUser.Fors.Covers
          (openedAt H (publicKeyOf H seed) signed
            (digestIndex (digestOf H (publicKeyOf H seed) message signature.randomness)))
          (digestLeaves (digestOf H (publicKeyOf H seed) message signature.randomness))) := by
  letI : ShakeTable := tableOf H
  have hverified := hverify
  rw [evalH_verify'] at hverified
  have hroot : (publicKeyOf H seed).root = evalWithAnswerFn (keccakOf H)
      (Seeded.treeRoot (publicKeyOf H seed).parameter topLayer rootTree seed :
        OracleComp HashSpec Digest) := by
    rw [publicKeyOf_eq]
    exact root_secretKeyOf H seed
  have hlog : ∀ x ∈ trace (keccakOf H) (publicKeyOf H seed) message signature,
      Sum.inl x ∈ logH H (Concrete.verify (publicKeyOf H seed) message signature) := by
    intro x hx
    rw [logH_verify]
    exact List.mem_map_of_mem hx
  rcases accepted_full_classification' (keccakOf H) (publicKeyOf H seed) seed message signature hb
      hroot hverified with
    ⟨counter, hcounter, hopening⟩ | ⟨j, -, htree⟩ | ⟨-, j, -, hreached, hwots⟩ | ⟨-, hfors, -⟩
  · by_cases hsame : ∃ e ∈ signed, e.1 = message ∧ e.2.randomness = signature.randomness
    · exfalso
      obtain ⟨e, he, hmessage, hrandomness⟩ := hsame
      have hcanonical := canonical_of_signed hsigned he
      have hindex : index (keccakOf H) (publicKeyOf H seed) e.1 e.2 =
          index (keccakOf H) (publicKeyOf H seed) message signature := by
        simp only [index, verificationDigest, hmessage, hrandomness]
      have hcounters : (fun lay => (e.2.layers lay).counter) = counter := by
        funext lay
        have hselection := selection_of_signed hsigned he
          (index (keccakOf H) (publicKeyOf H seed) message signature) lay
          (by rw [signedDigest_fst, hindex])
        have hchosen := hcounter lay
        simp only [chosenCounter, hselection, Option.map_some, Option.some.injEq] at hchosen
        exact hchosen
      rw [hcounters, hindex, hmessage] at hcanonical
      exact hfresh ⟨e, he, hmessage, canonicalOpening_unique (keccakOf H) (publicKeyOf H seed) seed
        message e.2 signature counter _ hcanonical hopening hrandomness⟩
    · obtain ⟨hland, -, hforsOpening⟩ := hopening
      rw [digestOf_signature]
      by_cases hcovered : MultiUser.Fors.Covers
          (openedAt H (publicKeyOf H seed) signed
            (digestIndex (verificationDigest (keccakOf H) (publicKeyOf H seed) message signature)))
          (digestLeaves (verificationDigest (keccakOf H) (publicKeyOf H seed) message signature))
      · exact Or.inr ⟨hsame, hland, hcovered⟩
      · left
        simp only [MultiUser.Fors.Covers, not_forall] at hcovered
        obtain ⟨κ, hunopened⟩ := hcovered
        have hmem := Fors.leafInput_mem (keccakOf H) (publicKeyOf H seed).parameter
          (index (keccakOf H) (publicKeyOf H seed) message signature)
          (digestLeaves (verificationDigest (keccakOf H) (publicKeyOf H seed) message signature))
          signature.fors κ
        rw [(hforsOpening κ).1] at hmem
        refine Breaks.hiddenSecret _ κ _ hunopened ?_
        rw [forsSecretH_eq]
        exact hlog _ (verification_fors_run _ _ message signature _ hmem)
  · exact Or.inl (breaks_of_treeHit H seed signed _ message signature j hlog htree)
  · exact Or.inl (breaks_of_wotsException hsigned message signature j hlog hreached hwots)
  · exact Or.inl (breaks_of_forsException H seed signed _ message signature _ _ _ hlog
      (verification_fors_run _ _ message signature) hfors)

end leanSphincs.MultiUser.Core

end
