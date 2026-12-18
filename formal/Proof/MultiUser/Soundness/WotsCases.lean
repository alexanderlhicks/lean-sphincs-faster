module

public import Proof.MultiUser.Soundness.Cases
public import Proof.MultiUser.Soundness.Walk

@[expose] public section

/-!
# The WOTS+C exceptions of the classification are breaks

The WOTS+C exception of the classification at a layer of the forgery's path (`WotsException`,
with the reached leaf of `Walk.lean`), read under the Keccak-256 answers and the SHAKE256 table of
`H`, is a break (`Events.lean`) of the key of `seed`, once the verifier's trace is in the log and
the listed signatures are the signer's (`Signed`):

* the counter of a listed signature at a layer is the first counter at which the canonical message
  of its key encodes (`firstEncoding_of_signed`), so at a key that it goes through, the reference
  choice of the classification is its counter and the chosen word (`selection_of_signed`), and a
  chain step below the chosen word is hidden (`chainHidden_of_lt`);
* a leaf output match or a chain output match is a `hashed` break, a hidden predecessor a
  `hiddenChain` break (`breaks_of_leafOutputMatch`, `breaks_of_chainException`);
* an encoding match at a key that a listed signature goes through is an `encodingCollision` break
  (`breaks_of_encodingMatch_used`);
* at a key that no listed signature goes through, a recovery that reaches the honest leaf is a break
  (`breaks_unused`): in its canonical case it queries the honest input of a chain step below the
  end of the chain, which is hidden there.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

variable [Params]

open Concrete Security SignatureWitness PrunedGraph

set_option linter.style.haveILetI false

section Signed

variable (H : HashFun) (seed : MasterSeed) (signed : List (Message × Signature))

/-- At every layer, the counter of a listed signature is the first counter at which the canonical
message of the key of that layer on the path of its digest index encodes, under the Keccak-256
answers and the SHAKE256 table of `H`. -/
theorem firstEncoding_of_signed (hsigned : Signed H seed signed) {e : Message × Signature}
    (he : e ∈ signed) (lay : Layer) :
    letI : ShakeTable := tableOf H
    ∃ word, Prefix.firstEncoding (keccakOf H) (publicKeyOf H seed).parameter lay
        (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
        (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
        (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed
          (signedDigest H (publicKeyOf H seed) e).1 lay) encodingAttemptLimit 0 =
      some ((e.2.layers lay).counter, word) := by
  letI : ShakeTable := tableOf H
  have hsign := hsigned e he
  rw [evalH_sign] at hsign
  obtain ⟨-, -, hlayers⟩ := Completeness.sign_spec (keccakOf H) (secretKeyOf H seed) e.1 hsign
  obtain ⟨hots, -⟩ := Completeness.signLayer_ots (keccakOf H) _ _ lay (hlayers lay)
  rw [Seeded.otsSign, Prefix.otsSignFrom_eq_firstEncoding, Option.map_eq_some_iff] at hots
  obtain ⟨⟨counter, word⟩, hfirst, hpair⟩ := hots
  simp only [Prod.mk.injEq] at hpair
  have hparam : (publicKeyOf H seed).parameter = (secretKeyOf H seed).parameter := by
    rw [publicKeyOf_eq]
  have hidx : (signedDigest H (publicKeyOf H seed) e).1 =
      digestIndex (Completeness.digestValue (keccakOf H) (secretKeyOf H seed) e.1
        e.2.randomness) := by
    simp only [signedDigest, digestOf_eq, publicKeyOf_eq]
    rfl
  have hcanon : ∀ index, canonicalMessage (keccakOf H) (secretKeyOf H seed).parameter seed index
      lay = Completeness.layerMessageValue (keccakOf H) (secretKeyOf H seed) index lay := by
    intro index
    have h := canonicalMessage_eq (keccakOf H) (secretKeyOf H seed) index lay
    rwa [secretKeyOf_seed] at h
  refine ⟨word, ?_⟩
  rw [hparam, hcanon, hidx, ← hpair.1]
  exact hfirst

variable {H seed signed}

/-- At a key that a listed signature goes through, the reference choice of the classification is the
signature's counter with the chosen word. -/
theorem selection_of_signed (hsigned : Signed H seed signed) {e : Message × Signature}
    (he : e ∈ signed) (index : Index) (lay : Layer)
    (hkey : keyAt (signedDigest H (publicKeyOf H seed) e).1 lay = keyAt index lay) :
    letI : ShakeTable := tableOf H
    ReferenceChoice.selection (keccakOf H) (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay)
        (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay) =
      some ((e.2.layers lay).counter,
        chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay) := by
  letI : ShakeTable := tableOf H
  obtain ⟨word, hfirst⟩ := firstEncoding_of_signed H seed signed hsigned he lay
  have hmsg : canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed
      (signedDigest H (publicKeyOf H seed) e).1 lay =
      canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay := by
    simp only [canonicalMessage, hkey]
  simp only [keyAt, Prod.mk.injEq] at hkey
  obtain ⟨-, htree, hleaf⟩ := hkey
  rw [htree, hleaf, hmsg] at hfirst
  have hsel : ReferenceChoice.selection (keccakOf H) (publicKeyOf H seed).parameter lay
      (treeIndexAt index lay) (leafIndexAt index lay)
      (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay) =
      some ((e.2.layers lay).counter, word) := hfirst
  rw [hsel, chosenWord, ReferenceChoice.word_of_some _ _ _ _ _ _ _ _ hsel]

/-- At a key that a listed signature goes through, its canonical message encodes under the
signature's counter to the chosen word. -/
theorem encode_of_signed (hsigned : Signed H seed signed) {e : Message × Signature}
    (he : e ∈ signed) (index : Index) (lay : Layer)
    (hkey : keyAt (signedDigest H (publicKeyOf H seed) e).1 lay = keyAt index lay) :
    letI : ShakeTable := tableOf H
    evalWithAnswerFn (keccakOf H) (encode (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay)
        (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay)
        (e.2.layers lay).counter : OracleComp HashSpec (Option Encoding)) =
      some (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay) := by
  letI : ShakeTable := tableOf H
  exact ReferenceChoice.firstEncoding_sound _ _ _ _ _ _ _ _ _ _
    (selection_of_signed hsigned he index lay hkey)

/-- A chain step below the digit of the chosen word is hidden: every listed signature through the
key opens that chain at the digit of the chosen word. -/
theorem chainHidden_of_lt (hsigned : Signed H seed signed) (index : Index) (lay : Layer)
    (chainIdx : ChainIndex) (step : ChainStep)
    (hstep : letI : ShakeTable := tableOf H
      step.val < (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay
        chainIdx).val) :
    ChainHidden H seed signed index lay chainIdx step := by
  letI : ShakeTable := tableOf H
  intro e he hkey
  refine ⟨chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay, ?_, hstep⟩
  rw [evalH_encode, keyMessageH_eq]
  exact encode_of_signed hsigned he index lay hkey

end Signed

section Exceptions

variable (H : HashFun) (seed : MasterSeed) (signed : List (Message × Signature)) (log : List D)

/-- A leaf output match at the key of layer `lay` on the path of `index`, in a trace in the log, is
a break. -/
theorem breaks_of_leafOutputMatch (index : Index) (lay : Layer) (trace : List HashInput)
    (hlog : ∀ x ∈ trace, Sum.inl x ∈ log)
    (h : letI : ShakeTable := tableOf H
      Wots.LeafOutputMatch (keccakOf H) (publicKeyOf H seed).parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) (Completeness.otsSecret (keccakOf H) (publicKeyOf H seed).parameter
          lay (treeIndexAt index lay) (leafIndexAt index lay) seed) trace) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  obtain ⟨endpoints, hne, hmem, hout⟩ := h
  have hends : (fun chainIdx => chainValueH H (publicKeyOf H seed).parameter seed lay
      (treeIndexAt index lay) (leafIndexAt index lay) chainIdx (chainLength - 1)) =
      fun chainIdx => Chain.honestChain (keccakOf H) (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay) chainIdx
        (Completeness.otsSecret (keccakOf H) (publicKeyOf H seed).parameter lay
          (treeIndexAt index lay) (leafIndexAt index lay) seed chainIdx) (chainLength - 1) :=
    funext fun chainIdx => chainValueH_eq H _ seed _ _ _ chainIdx _
  refine Breaks.hashed _ _ _ (HonestInput.leaf index lay)
    (by rw [Short.leafPayload_length, Short.leafPayload_length]) ?_ (hlog _ hmem) ?_
  · rw [hends]
    exact hne
  · rw [hends]
    refine hout.trans ?_
    simp only [Wots.canonicalLeaf, leafHash, Completeness.eval_tweakableHash]
    rfl

variable {H seed signed log}

/-- A chain exception at the key of layer `lay` on the path of `index`, relative to the chosen word,
in a trace in the log, is a break: a hidden predecessor (`hiddenChain`) or a chain output match
(`hashed`). -/
theorem breaks_of_chainException (hsigned : Signed H seed signed) (index : Index) (lay : Layer)
    (trace : List HashInput) (hlog : ∀ x ∈ trace, Sum.inl x ∈ log)
    (h : letI : ShakeTable := tableOf H
      Wots.ChainException (keccakOf H) (publicKeyOf H seed).parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay)
        (Completeness.otsSecret (keccakOf H) (publicKeyOf H seed).parameter lay
          (treeIndexAt index lay) (leafIndexAt index lay) seed) trace) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  rcases Wots.ChainException.hidden_or_output _ _ _ _ _ _ _ h with
    ⟨chainIdx, step, hstep, hmem⟩ | ⟨chainIdx, step, payload, hmem, hne, hout⟩
  · refine Breaks.hiddenChain index lay chainIdx step
      (chainHidden_of_lt hsigned index lay chainIdx step hstep) ?_
    rw [chainValueH_eq]
    exact hlog _ hmem
  · refine Breaks.hashed _ _ (bytesLE hashBytes payload) (HonestInput.chain index lay chainIdx step)
      (by rw [Short.bytes16_length, Short.bytes16_length]) ?_ (hlog _ hmem) ?_
    · intro heq
      rw [chainValueH_eq] at heq
      exact hne (bytesLE_injective heq)
    · rw [chainValueH_eq]
      exact hout.trans (Chain.honestChain_succ _ _ _ _ _ _ _ step.val step.isLt)

/-- An encoding match at the key of layer `lay` on the path of `index`, through which a listed
signature goes, in a trace in the log, is an encoding collision with that signature. -/
theorem breaks_of_encodingMatch_used (hsigned : Signed H seed signed) (index : Index)
    (lay : Layer) (trace : List HashInput) (hlog : ∀ x ∈ trace, Sum.inl x ∈ log)
    {e : Message × Signature} (he : e ∈ signed)
    (hkey : keyAt (signedDigest H (publicKeyOf H seed) e).1 lay = keyAt index lay)
    (h : letI : ShakeTable := tableOf H
      ReferenceChoice.EncodingMatch (keccakOf H) (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay)
        (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay) trace) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  obtain ⟨message, counter, hlength, hexempt, hmem, hout, -⟩ := h
  have hsel := selection_of_signed hsigned he index lay hkey
  have htarget := ReferenceChoice.same_word_target (keccakOf H) (publicKeyOf H seed).parameter lay
    (treeIndexAt index lay) (leafIndexAt index lay)
    (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay)
    (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay)
    (e.2.layers lay).counter (encode_of_signed hsigned he index lay hkey)
  have hkey' := hkey
  simp only [keyAt, Prod.mk.injEq] at hkey'
  obtain ⟨-, htree, hleaf⟩ := hkey'
  have hmsg : keyMessageH H (publicKeyOf H seed).parameter seed lay
      (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
      (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay) =
      canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay := by
    rw [htree, hleaf, keyMessageH_eq]
    rfl
  refine Breaks.encodingCollision e he lay message counter hlength ?_ ?_ ?_
  · rw [hmsg]
    intro heq
    apply hexempt
    simp only [ReferenceChoice.exemptInput, hsel, Option.map_some, Wots.encodingInput, heq]
  · rw [htree, hleaf]
    exact hlog _ hmem
  · rw [hmsg, htree, hleaf]
    exact hout.trans htarget.symm

/-- At the key of layer `lay` on the path of `index`, through which no listed signature goes, a
recovery in a trace in the log that reaches the honest leaf is a break: a leaf output match, a
chain exception, or (in its canonical case) the honest input of a chain step below the end of a
chain, at the digit of the chosen word, which is hidden since no listed signature opens the key. -/
theorem breaks_unused (hsigned : Signed H seed signed) (index : Index) (lay : Layer)
    (trace : List HashInput) (hlog : ∀ x ∈ trace, Sum.inl x ∈ log)
    (hunused : ¬∃ e ∈ signed,
      keyAt (signedDigest H (publicKeyOf H seed) e).1 lay = keyAt index lay)
    (message : HashInput) (hmsg : message.length = hashBytes) (counter : Counter)
    (values : ChainIndex → Digest)
    (hrun : letI : ShakeTable := tableOf H
      ContainsRun (keccakOf H) trace (otsLeaf (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay) message counter values))
    (hleaf : letI : ShakeTable := tableOf H
      evalWithAnswerFn (keccakOf H) (otsLeaf (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay) message counter values :
          OracleComp HashSpec (Option Digest)) =
        some (Wots.canonicalLeaf (keccakOf H) (publicKeyOf H seed).parameter lay
          (treeIndexAt index lay) (leafIndexAt index lay)
          (Completeness.otsSecret (keccakOf H) (publicKeyOf H seed).parameter lay
            (treeIndexAt index lay) (leafIndexAt index lay) seed))) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  obtain ⟨candidate, hencode⟩ : ∃ candidate, evalWithAnswerFn (keccakOf H)
      (encode (publicKeyOf H seed).parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        message counter : OracleComp HashSpec (Option Encoding)) = some candidate := by
    cases hc : evalWithAnswerFn (keccakOf H)
        (encode (publicKeyOf H seed).parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
          message counter : OracleComp HashSpec (Option Encoding)) with
    | none => simp [otsLeaf, evalWithAnswerFn_bind, hc] at hleaf
    | some candidate => exact ⟨candidate, rfl⟩
  have hvalid := ReferenceChoice.word_valid (keccakOf H) (publicKeyOf H seed).parameter lay
    (treeIndexAt index lay) (leafIndexAt index lay)
    (canonicalMessage (keccakOf H) (publicKeyOf H seed).parameter seed index lay)
  rcases Wots.otsLeaf_classification (keccakOf H) (publicKeyOf H seed).parameter lay
      (treeIndexAt index lay) (leafIndexAt index lay)
      (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay) _ message hmsg
      counter values candidate trace hvalid hencode hrun hleaf with
    ⟨rfl, hvalues⟩ | hmatch | hchain
  · obtain ⟨chainIdx, hlt⟩ := exists_digit_lt hvalid
    have hrange : (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay
        chainIdx).val + 0 < chainLength - 1 := hlt
    have hchainRun := Wots.otsLeaf_chain_run (keccakOf H) (publicKeyOf H seed).parameter lay
      (treeIndexAt index lay) (leafIndexAt index lay) message counter values _ trace hencode hrun
      chainIdx
    have hquery := Chain.chainWalk_query_mem (keccakOf H) (publicKeyOf H seed).parameter lay
      (treeIndexAt index lay) (leafIndexAt index lay) chainIdx
      (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay chainIdx).val
      (chainLength - 1 -
        (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay chainIdx).val)
      (values chainIdx) 0 (by omega) hrange
    have hvalue : Chain.walkValue (keccakOf H) (publicKeyOf H seed).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay) chainIdx
        (chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay chainIdx).val
        (values chainIdx) 0 =
        chainValueH H (publicKeyOf H seed).parameter seed lay (treeIndexAt index lay)
          (leafIndexAt index lay) chainIdx
          ((chosenWord (keccakOf H) (publicKeyOf H seed).parameter seed index lay chainIdx).val
            + 0) := by
      rw [chainValueH_eq, hvalues chainIdx]
      simp only [Chain.walkValue, chainWalk, evalWithAnswerFn_pure, Nat.add_zero]
      rfl
    refine Breaks.hiddenChain index lay chainIdx ⟨_, hrange⟩
      (fun e he hkey => absurd ⟨e, he, hkey⟩ hunused) ?_
    rw [← hvalue]
    exact hlog _ (hchainRun _ hquery)
  · exact breaks_of_leafOutputMatch H seed signed log index lay trace hlog hmatch
  · exact breaks_of_chainException hsigned index lay trace hlog hchain

/-- A WOTS+C exception of the classification at a layer whose recovery reached the honest leaf,
with the verifier's trace in the log, is a break. -/
theorem breaks_of_wotsException (hsigned : Signed H seed signed) (message : Message)
    (signature : Signature) (j : Nat)
    (hlog : ∀ x ∈ trace (keccakOf H) (publicKeyOf H seed) message signature, Sum.inl x ∈ log)
    (hreached : letI : ShakeTable := tableOf H
      LeafReached (keccakOf H) (publicKeyOf H seed) seed message signature j)
    (h : letI : ShakeTable := tableOf H
      WotsException (keccakOf H) (publicKeyOf H seed) seed message signature (layerUp j)) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  rcases h with hencoding | hleaf | hchain
  · by_cases hused : ∃ e ∈ signed, keyAt (signedDigest H (publicKeyOf H seed) e).1 (layerUp j) =
        keyAt (index (keccakOf H) (publicKeyOf H seed) message signature) (layerUp j)
    · obtain ⟨e, he, hkey⟩ := hused
      exact breaks_of_encodingMatch_used hsigned _ _ _ hlog he hkey hencoding
    · obtain ⟨hrun, hleafValue⟩ := hreached
      exact breaks_unused hsigned _ _ _ hlog hused _
        (verificationMessage_length _ _ message signature j) _ _ hrun hleafValue
  · exact breaks_of_leafOutputMatch H seed signed log _ _ _ hlog hleaf
  · exact breaks_of_chainException hsigned _ _ _ hlog hchain

end Exceptions

end leanSphincs.MultiUser.Core

end
