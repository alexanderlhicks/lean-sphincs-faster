module

public import Proof.Classification.Accepted

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The walk of an accepted signature, keeping the leaf of a WOTS+C exception

`SignatureWitness.accepted_full_classification` (`Classification/Accepted.lean`) classifies an
accepted signature: canonical opening, tree hit, WOTS+C exception or FORS exception. A WOTS+C
exception there does not record that the verifier's recovery at that layer reached the honest leaf
of its key, which the soundness proof needs at a key that no signature used (an encoding match
there has no signed encoding to collide with). This file repeats the walk of
`Classification/Accepted.lean` (`layer_step`, `walk_classification`,
`accepted_recovered_classification`, `accepted_full_classification`) with that fact,
`LeafReached`, kept next to every WOTS+C exception. The proofs are those of
`Classification/Accepted.lean`.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete Security SignatureWitness PrunedGraph

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

variable [Params] [ShakeTable]

/-- At the layer `j` steps above the bottom, the verifier ran the WOTS+C recovery of the forgery's
message, counter and chain values, and it returned the honest leaf of the key. -/
def LeafReached (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (j : Nat) : Prop :=
  ContainsRun f (trace f pk message signature)
    (otsLeaf pk.parameter (layerUp j) (keyTree (index f pk message signature) (layerUp j))
      (keyLeaf (index f pk message signature) (layerUp j))
      (verificationMessage f pk message signature j) (signature.layers (layerUp j)).counter
      (signature.layers (layerUp j)).chainValues) ∧
  evalWithAnswerFn f (otsLeaf pk.parameter (layerUp j)
      (keyTree (index f pk message signature) (layerUp j))
      (keyLeaf (index f pk message signature) (layerUp j))
      (verificationMessage f pk message signature j) (signature.layers (layerUp j)).counter
      (signature.layers (layerUp j)).chainValues : OracleComp HashSpec (Option Digest)) =
    some (Wots.canonicalLeaf f pk.parameter (layerUp j)
      (keyTree (index f pk message signature) (layerUp j))
      (keyLeaf (index f pk message signature) (layerUp j))
      (Completeness.otsSecret f pk.parameter (layerUp j)
        (keyTree (index f pk message signature) (layerUp j))
        (keyLeaf (index f pk message signature) (layerUp j)) seed))

omit [ShakeTable] in
theorem verificationMessage_length (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (j : Nat) :
    (verificationMessage f pk message signature j).length = hashBytes := by
  unfold verificationMessage walkMessage; cases j <;> simp [rootPayload, bytesLE_length]

/-- `SignatureWitness.layer_step`, with `LeafReached` next to the WOTS+C exception. -/
theorem layer_step' (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) (j : Nat) (hj : j < numLayers)
    (hfold : walkFold f pk.parameter (index f pk message signature) signature
        (verificationFors f pk message signature) j =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
        (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest)) :
    (ChosenLayer f pk seed message signature (layerUp j) ∧
        verificationMessage f pk message signature j =
          canonicalMessage f pk.parameter seed (index f pk message signature) (layerUp j)) ∨
      TreeHit f pk seed message signature j ∨
      (LeafReached f pk seed message signature j ∧
        WotsException f pk seed message signature (layerUp j)) := by
  obtain ⟨-, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers
  obtain ⟨⟨value, hvalue⟩, hrunLeaf, hrunFold⟩ := hlayers j hj
  set leaf := index f pk message signature with hleafdef
  set lay := layerUp j with hlaydef
  change layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j) =
    some value at hvalue
  have hfold' : evalWithAnswerFn f (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay) value : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter lay (keyTree leaf lay) seed :
        OracleComp HashSpec Digest) := by
    rw [← hfold]
    change _ = layerFold f pk.parameter leaf signature lay
      ((layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j)).getD 0)
    rw [hvalue, Option.getD_some]
    rfl
  have hrunFold' : ContainsRun f (trace f pk message signature)
      (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) (signaturePath signature lay)
        (layerHeight lay) value) := by
    have h := hrunFold
    change ContainsRun f _ (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay)
      ((layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j)).getD 0)) at h
    rwa [hvalue, Option.getD_some] at h
  have hkept : Kept lay (keyLeaf leaf lay) :=
    Completeness.kept_leafIndexAt leaf hland lay
  have hactive : KeyActive lay (keyTree leaf lay) (keyLeaf leaf lay) := ⟨leaf, hland, rfl, rfl⟩
  rcases inside_subtree_treeFold_witness f pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay)
      (signaturePath signature lay) value hkept hfold' with hopen | hmatch
  · have hcanonical : evalWithAnswerFn f (otsLeaf pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        (verificationMessage f pk message signature j) (signature.layers lay).counter
        (signature.layers lay).chainValues : OracleComp HashSpec (Option Digest)) =
        some (Wots.canonicalLeaf f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)) :=
      hvalue.trans (congrArg some (hopen.1.trans (canonical_wots_leaf f pk.parameter seed _ _ _)))
    have hreached : LeafReached f pk seed message signature j := ⟨hrunLeaf, hcanonical⟩
    obtain ⟨candidate, hencode⟩ : ∃ candidate, evalWithAnswerFn f
        (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (verificationMessage f pk message signature j) (signature.layers lay).counter :
          OracleComp HashSpec (Option Encoding)) = some candidate := by
      cases henc : evalWithAnswerFn f
          (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
            (verificationMessage f pk message signature j) (signature.layers lay).counter :
            OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [otsLeaf, evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure,
            reduceCtorEq] at hcanonical
      | some candidate => exact ⟨candidate, rfl⟩
    rcases ReferenceChoice.otsLeaf_classification f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
        (canonicalMessage f pk.parameter seed leaf lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)
        (verificationMessage f pk message signature j)
        (verificationMessage_length f pk message signature j)
        (signature.layers lay).counter
        (signature.layers lay).chainValues candidate (trace f pk message signature)
        hencode hrunLeaf hcanonical with
      ⟨counter, hselected, hmsg, hcounter, hvalues⟩ | hencoding | hleafMatch | hchain
    · refine Or.inl ⟨⟨counter, ?_, hcounter, funext hvalues, ?_⟩, hmsg⟩
      · simp only [chosenCounter, ← hleafdef, hselected, Option.map_some]
      · funext level
        have hp := hopen.2 level.val level.isLt
        simpa only [signaturePath, canonicalTreePath, dite_eq_left level.isLt] using hp
    · exact Or.inr (Or.inr ⟨hreached, Or.inl hencoding⟩)
    · exact Or.inr (Or.inr ⟨hreached, Or.inr (Or.inl hleafMatch)⟩)
    · exact Or.inr (Or.inr ⟨hreached, Or.inr (Or.inr hchain)⟩)
  · exact Or.inr (Or.inl ⟨⟨leaf, hland, rfl⟩, value, hvalue, hrunFold',
      Or.inl ⟨keyLeaf leaf lay, hactive, hmatch⟩⟩)

/-- `SignatureWitness.walk_classification`, with `LeafReached` next to the WOTS+C exception. -/
theorem walk_classification' (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) :
    ∀ j, j < numLayers →
      walkFold f pk.parameter (index f pk message signature) signature
          (verificationFors f pk message signature) j =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
          (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest) →
      ((∀ j', j' ≤ j → ChosenLayer f pk seed message signature (layerUp j')) ∧
          verificationFors f pk message signature = canonicalFors f pk.parameter seed
            (index f pk message signature)) ∨
        (∃ j', j' ≤ j ∧ TreeHit f pk seed message signature j') ∨
        (∃ j', j' ≤ j ∧ LeafReached f pk seed message signature j' ∧
          WotsException f pk seed message signature (layerUp j')) := by
  intro j
  induction j with
  | zero =>
      intro hj hfold
      rcases layer_step' f pk seed message signature hverified hland 0 hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · left
        refine ⟨fun j' hj' => by rw [Nat.le_zero.mp hj']; exact hchosen, ?_⟩
        rw [canonicalMessage_bottom] at hmsg
        exact bytesLE_injective hmsg
      · exact Or.inr (Or.inl ⟨0, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨0, le_rfl, hwots⟩)
  | succ j ih =>
      intro hj hfold
      rcases layer_step' f pk seed message signature hverified hland (j + 1) hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · rw [canonicalMessage_succ f pk.parameter seed _ j hj] at hmsg
        have hbelow : walkFold f pk.parameter (index f pk message signature) signature
            (verificationFors f pk message signature) j =
            evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
              (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest) := by
          have h : rootPayload (walkFold f pk.parameter (index f pk message signature) signature
              (verificationFors f pk message signature) j) = _ := hmsg
          exact bytesLE_injective h
        rcases ih (by omega) hbelow with ⟨hall, hfors⟩ | ⟨j', hj', htree⟩ | ⟨j', hj', hwots⟩
        · refine Or.inl ⟨fun j' hj' => ?_, hfors⟩
          rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
          · exact hall j' (by omega)
          · rw [show j' = j + 1 by omega]; exact hchosen
        · exact Or.inr (Or.inl ⟨j', by omega, htree⟩)
        · exact Or.inr (Or.inr ⟨j', by omega, hwots⟩)
      · exact Or.inr (Or.inl ⟨j + 1, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨j + 1, le_rfl, hwots⟩)

/-- `SignatureWitness.accepted_recovered_classification`, with `LeafReached` next to the WOTS+C
exception. -/
theorem accepted_recovered_classification' (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
      RecoveredOpening f pk seed message signature counter) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ∃ j, j < numLayers ∧ LeafReached f pk seed message signature j ∧
        WotsException f pk seed message signature (layerUp j)) := by
  obtain ⟨hpk, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers hpk
  set leaf := index f pk message signature with hleafdef
  have htop : layerUp (numLayers - 1) = topLayer := layerUp_top
  have hd : numLayers - 1 < numLayers := Nat.sub_lt numLayers_pos Nat.one_pos
  have hfoldTop : walkFold f pk.parameter leaf signature (verificationFors f pk message signature)
      (numLayers - 1) = evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp (numLayers - 1))
        (keyTree leaf (layerUp (numLayers - 1))) seed : OracleComp HashSpec Digest) := by
    rw [htop]
    simp only [keyTree, Completeness.treeIndexAt_top, ← hroot]
    exact hpk
  by_cases hland : Landed leaf
  · rcases walk_classification' f pk seed message signature hverified hland (numLayers - 1) hd hfoldTop with
      ⟨hall, hfors⟩ | ⟨j, hj, htree⟩ | ⟨j, hj, hwots⟩
    · have hchosen : ∀ lay, ChosenLayer f pk seed message signature lay := by
        intro lay
        have hlay : layerUp (numLayers - 1 - lay.val) = lay := by
          apply Fin.ext; simp only [layerUp]; have := lay.isLt; omega
        rw [← hlay]
        exact hall _ (by omega)
      choose counter hcounter hcanon using hchosen
      exact Or.inl ⟨counter, hcounter, hland, hcanon, hfors⟩
    · exact Or.inr (Or.inl ⟨j, by omega, htree⟩)
    · exact Or.inr (Or.inr ⟨hland, j, by omega, hwots⟩)
  · obtain ⟨⟨value, hvalue⟩, -, hrunFold⟩ := hlayers (numLayers - 1) hd
    obtain ⟨landed, hlanded⟩ := exists_landed
    rw [htop] at hvalue hrunFold
    have hfold' : evalWithAnswerFn f (treeFold pk.parameter topLayer rootTree (keyLeaf leaf topLayer)
        (signaturePath signature topLayer) (layerHeight topLayer) value : OracleComp HashSpec Digest) =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter topLayer rootTree seed :
          OracleComp HashSpec Digest) := by
      rw [← hroot, ← hpk]
      unfold walkFold
      rw [htop]
      change _ = layerFold f pk.parameter leaf signature topLayer
        ((layerLeaf f pk.parameter leaf signature topLayer
          (verificationMessage f pk message signature (numLayers - 1))).getD 0)
      rw [hvalue, Option.getD_some]
      unfold layerFold
      rw [Completeness.treeIndexAt_top]
    have hrunFold' : ContainsRun f (trace f pk message signature)
        (treeFold pk.parameter topLayer rootTree (keyLeaf leaf topLayer) (signaturePath signature topLayer)
          (layerHeight topLayer) value) := by
      have h := hrunFold
      rw [hvalue, Option.getD_some, Completeness.treeIndexAt_top] at h
      exact h
    have houtside : ¬Kept topLayer (keyLeaf leaf topLayer) :=
      fun h => hland (Completeness.landed_of_kept_top leaf h)
    have hhit : TreeHit f pk seed message signature (numLayers - 1) := by
      unfold TreeHit
      simp only [keyTree, keyLeaf]
      rw [htop, Completeness.treeIndexAt_top]
      refine ⟨treeActive_rootTree, value, hvalue, hrunFold', ?_⟩
      rcases outside_witness_address f pk.parameter seed (keyLeaf leaf topLayer)
          (leafIndexAt landed topLayer) (signaturePath signature topLayer) value hb
          (Completeness.kept_leafIndexAt landed hlanded topLayer) houtside
          (Completeness.leafIndexAt_lt leaf topLayer) (Completeness.leafIndexAt_lt landed topLayer)
          hfold' with hmatch | hsurrogate
      · exact Or.inl ⟨leafIndexAt landed topLayer,
          ⟨landed, hlanded, by rw [Completeness.treeIndexAt_top], rfl⟩, hmatch⟩
      · exact Or.inr ⟨rfl, hsurrogate⟩
    exact Or.inr (Or.inl ⟨numLayers - 1, hd, hhit⟩)

/-- `SignatureWitness.accepted_full_classification`, with `LeafReached` next to the WOTS+C
exception: an accepted signature has a canonical opening with the chosen counters and words, a tree
hit, a WOTS+C exception at a layer whose recovery reached the honest leaf, or a FORS exception. -/
theorem accepted_full_classification' (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ∃ j, j < numLayers ∧ LeafReached f pk seed message signature j ∧
        WotsException f pk seed message signature (layerUp j)) ∨
    (Landed (index f pk message signature) ∧ ForsException f pk seed message signature) := by
  rcases accepted_recovered_classification' f pk seed message signature hb hroot hverified with
    ⟨counter, hcounter, hland, hlayers, hfors⟩ | htree | hwots
  · rcases Fors.recover_classification f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors
        hfors with hforsOpening | hforsException
    · exact Or.inl ⟨counter, hcounter, hland, hlayers, hforsOpening⟩
    · refine Or.inr (Or.inr (Or.inr ⟨hland, hforsException, ?_⟩))
      obtain ⟨input, canonicalInput, hinput, hne, hout⟩ :=
        Fors.Exception.queried_output_match f pk.parameter (index f pk message signature) seed
          (digestLeaves (verificationDigest f pk message signature)) signature.fors
          hforsException
      exact ⟨input, canonicalInput, verification_fors_run f pk message signature input hinput, hne, hout⟩
  · exact Or.inr (Or.inl htree)
  · exact Or.inr (Or.inr (Or.inl hwots))

end leanSphincs.MultiUser.Core

end
