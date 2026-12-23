module

public import Proof.MultiUser.Soundness.Values
public import Proof.MultiUser.Soundness.Honest

@[expose] public section

/-!
# The exceptions of the classification are breaks

The tree and FORS exceptions of the single-user classification (`Classification/`, `Walk.lean`),
read under the Keccak-256 answers and the SHAKE256 table of `H`, are breaks (`Events.lean`) of the
key of `seed`, once the verifier's trace is in the log (`hlog`):

* a tree hit (`breaks_of_treeHit`): a match with an honest node of the kept part or of the spine
  (`hashed`, through `honest_tree_input`), or a surrogate preimage (`surrogate`);
* a FORS exception (`breaks_of_forsException`): a FORS leaf, node or roots match (`hashed`).

The WOTS+C exceptions are in `WotsCases.lean`.
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

variable [Params]

open Concrete Security SignatureWitness PrunedGraph

set_option linter.style.haveILetI false

section Tree

variable (H : HashFun) (seed : MasterSeed) (parameter : PublicParameter)

/-- The input of the canonical fold at a kept leaf, at a level of its tree, is an honest input: a
node of the kept part, or above it (in the top tree) a node of the spine. -/
theorem honest_tree_input (lay : Layer) (tree : TreeIndex) (reference : LeafIndex)
    (hreference : KeyActive lay tree reference) (level : Nat) (hlevel : level < layerHeight lay) :
    letI : ShakeTable := tableOf H
    ∃ honest, HonestInput H parameter seed
        (.node lay tree (level + 1) (reference.val / 2 ^ (level + 1))) honest ∧
      honest.length = 2 * hashBytes ∧
      merkleInput (keccakOf H) parameter (fun height index => .node lay tree height index)
          reference.val (canonicalTreePath (keccakOf H) parameter lay tree seed reference)
          (Completeness.node (keccakOf H) parameter lay tree seed 0 reference.val) level =
        tweakableHashInput parameter (.node lay tree (level + 1) (reference.val / 2 ^ (level + 1)))
          honest := by
  letI : ShakeTable := tableOf H
  obtain ⟨index', hland', rfl, rfl⟩ := hreference
  have hkept : Kept lay (leafIndexAt index' lay) := Completeness.kept_leafIndexAt index' hland' lay
  have hlt : (leafIndexAt index' lay).val < 2 ^ keptHeight lay := by
    have h0 : (leafIndexAt index' lay).val / 2 ^ keptHeight lay = 0 := hkept
    rwa [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at h0
  by_cases hlow : level < keptHeight lay
  · refine ⟨nodePayload
        (nodeH H parameter seed lay (treeIndexAt index' lay) level
          (2 * ((leafIndexAt index' lay).val / 2 ^ (level + 1))))
        (nodeH H parameter seed lay (treeIndexAt index' lay) level
          (2 * ((leafIndexAt index' lay).val / 2 ^ (level + 1)) + 1)),
      HonestInput.node index' lay level _ hlow ?_, Short.nodePayload_length _ _, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        Nat.sub_add_cancel (by omega : level + 1 ≤ keptHeight lay)]
      exact hlt
    · unfold merkleInput
      rw [merkleValue_canonical_below _ _ _ _ _ _ level hlow.le,
        canonicalTreePath_below _ _ _ _ _ _ level hlow, ordered_children, nodeH_eq, nodeH_eq]
  · have htop : lay = topLayer := by
      by_contra hne
      have := Completeness.keptHeight_of_ne_top lay (fun h0 => hne (Fin.ext h0))
      omega
    subst htop
    rw [Completeness.treeIndexAt_top]
    obtain ⟨steps, rfl⟩ : ∃ steps, level = keptHeight topLayer + steps :=
      ⟨level - keptHeight topLayer, by omega⟩
    have hidx : (leafIndexAt index' topLayer).val / 2 ^ (keptHeight topLayer + steps + 1) = 0 := by
      rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    have hbit : (leafIndexAt index' topLayer).val.testBit (keptHeight topLayer + steps) = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hidx]
    refine ⟨nodePayload (spineH H parameter seed steps)
        (surrogateH H parameter seed (keptHeight topLayer + steps)),
      HonestInput.spine steps hlevel, Short.nodePayload_length _ _, ?_⟩
    unfold merkleInput
    rw [hidx, hbit]
    have hspine := merkleValue_canonical_spine (keccakOf H) parameter topLayer rootTree seed
      (leafIndexAt index' topLayer) (Completeness.kept_leafIndexAt index' hland' topLayer) steps
      hlevel.le
    simp only [orderedPayload, Bool.false_eq_true, ↓reduceIte]
    rw [hspine, canonicalTreePath_surrogate _ _ _ _ _ _ _ (Nat.le_add_right _ _) hlevel,
      spineH_eq H parameter seed steps hlevel.le,
      surrogateH_eq H parameter seed (Nat.le_add_right _ _) hlevel]

theorem boundaryIndex_eq (level : Nat) : boundaryIndex level = 1 := by
  simp only [boundaryIndex, spineIndex, Nat.zero_div]
  rfl

variable (signed : List (Message × Signature)) (log : List D) (message : Message)
  (signature : Signature)

/-- A tree hit of the classification is a break. -/
theorem breaks_of_treeHit (j : Nat)
    (hlog : ∀ x ∈ trace (keccakOf H) (publicKeyOf H seed) message signature, Sum.inl x ∈ log)
    (h : letI : ShakeTable := tableOf H
      TreeHit (keccakOf H) (publicKeyOf H seed) seed message signature j) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  obtain ⟨-, value, -, hrun, hcase⟩ := h
  generalize layerUp j = lay at hrun hcase
  generalize htree : keyTree (index (keccakOf H) (publicKeyOf H seed) message signature) lay = tree
    at hrun hcase
  generalize keyLeaf (index (keccakOf H) (publicKeyOf H seed) message signature) lay = leaf
    at hrun hcase
  generalize signaturePath signature lay = path at hrun hcase
  have hmem : ∀ level, level < layerHeight lay →
      merkleInput (keccakOf H) (publicKeyOf H seed).parameter
        (fun height index => .node lay tree height index) leaf.val path value level ∈
        trace (keccakOf H) (publicKeyOf H seed) message signature := by
    intro level hlevel
    apply hrun
    rw [← merkleFold_treeFold]
    exact merkleInput_mem _ _ _ leaf.val path value (layerHeight lay) level hlevel
  rcases hcase with ⟨reference, hreference, level, hlevel, hparent, hne, hout⟩ |
    ⟨hlaytop, level, hlevel, ⟨hlower, hpositive, hsurrogate⟩, haddress⟩
  · obtain ⟨honest, hhonest, hlength, hinput⟩ := honest_tree_input H seed
      (publicKeyOf H seed).parameter lay tree reference hreference level hlevel
    have hx := hlog _ (hmem level hlevel)
    unfold merkleInput at hx hne hout
    rw [hparent] at hx hne hout
    unfold merkleInput at hinput
    rw [hinput] at hne
    refine Breaks.hashed _ honest _ hhonest ?_ (fun heq => hne (by rw [heq])) hx ?_
    · rw [orderedPayload_length, hlength]
    · refine hout.trans ?_
      rw [merkleValue_succ]
      unfold merkleInput
      rw [hinput]
      rfl
  · subst hlaytop
    rw [keyTree, Completeness.treeIndexAt_top] at htree
    subst htree
    have hx := hlog _ (hmem (level - 1) (by omega))
    unfold merkleInput at hx hsurrogate
    rw [Nat.sub_add_cancel hpositive, haddress, boundaryIndex_eq] at hx hsurrogate
    refine Breaks.surrogate level hlower hlevel _ (orderedPayload_length _ _ _) hx ?_
    rw [surrogateH_eq H _ seed hlower hlevel]
    exact hsurrogate

end Tree

section ForsCase

variable (H : HashFun) (seed : MasterSeed) (signed : List (Message × Signature)) (log : List D)
  (message : Message) (signature : Signature)

/-- A FORS exception of the classification, at an opening that the verifier ran, is a break. -/
theorem breaks_of_forsException (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening)
    (hlog : ∀ x ∈ trace (keccakOf H) (publicKeyOf H seed) message signature, Sum.inl x ∈ log)
    (hrun : ContainsRun (keccakOf H) (trace (keccakOf H) (publicKeyOf H seed) message signature)
      (forsRecover (publicKeyOf H seed).parameter index leaves opening))
    (h : letI : ShakeTable := tableOf H
      Fors.Exception (keccakOf H) (publicKeyOf H seed).parameter index seed leaves opening) :
    Breaks H seed signed log := by
  letI : ShakeTable := tableOf H
  rcases h with ⟨κ, hne, heq⟩ | ⟨κ, level, hlevel, hnode⟩ | hroots
  · refine Breaks.hashed _ _ _ (HonestInput.forsLeaf index κ (leaves κ))
      (by rw [Short.bytes16_length, Short.bytes16_length]) ?_
      (hlog _ (hrun _ (Fors.leafInput_mem _ _ index leaves opening κ))) ?_
    · intro hbytes
      rw [forsSecretH_eq] at hbytes
      exact hne (bytesLE_injective hbytes)
    · simp only [Fors.leafValue, forsLeafHash, Completeness.eval_tweakableHash] at heq
      rw [forsSecretH_eq]
      exact heq
  · obtain ⟨-, hne, hout⟩ := hnode
    have hj : (leaves κ).val / 2 ^ (level + 1) < 2 ^ (forsHeight - (level + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        Nat.sub_add_cancel (by omega : level + 1 ≤ forsHeight)]
      exact (leaves κ).isLt
    have hjlt : (leaves κ).val / 2 ^ (level + 1) < 2 ^ forsHeight :=
      lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hhonest := HonestInput.forsNode (H := H) (parameter := (publicKeyOf H seed).parameter)
      (seed := seed) index κ ⟨level, hlevel⟩ ⟨_, hjlt⟩ hj
    have hinput : merkleInput (keccakOf H) (publicKeyOf H seed).parameter (Fors.forsDomain index κ)
        (leaves κ).val (Fors.extendPath (Fors.canonicalPath (keccakOf H)
          (publicKeyOf H seed).parameter index κ seed (leaves κ)))
        (Fors.leafValue (keccakOf H) (publicKeyOf H seed).parameter index κ (leaves κ)
          (Completeness.forsSecretValue (keccakOf H) (publicKeyOf H seed).parameter index κ seed
            (leaves κ))) level =
        tweakableHashInput (publicKeyOf H seed).parameter
          (.forsNode index κ ⟨level, hlevel⟩ ⟨_, hjlt⟩)
          (nodePayload
            (forsNodeH H (publicKeyOf H seed).parameter seed index κ level
              (2 * ((leaves κ).val / 2 ^ (level + 1))))
            (forsNodeH H (publicKeyOf H seed).parameter seed index κ level
              (2 * ((leaves κ).val / 2 ^ (level + 1)) + 1))) := by
      unfold merkleInput
      rw [forsDomain_succ _ _ _ _ hlevel hjlt,
        merkleValue_fors_canonical _ _ _ _ _ _ level hlevel.le,
        extendPath_canonical _ _ _ _ _ _ level hlevel, ordered_children, forsNodeH_eq,
        forsNodeH_eq]
    have hx := hlog _ (hrun _ (Fors.nodeInput_mem _ _ index leaves opening κ level hlevel))
    unfold merkleInput at hx hne hout
    rw [forsDomain_succ _ _ _ _ hlevel hjlt] at hx hne hout
    have hinput' := hinput
    unfold merkleInput at hinput'
    rw [forsDomain_succ _ _ _ _ hlevel hjlt] at hinput'
    rw [hinput'] at hne
    refine Breaks.hashed _ _ _ hhonest ?_ (fun heq => hne (by rw [heq])) hx ?_
    · rw [orderedPayload_length, Short.nodePayload_length]
    · refine hout.trans ?_
      rw [merkleValue_succ, hinput]
      rfl
  · obtain ⟨hne, hout⟩ := hroots
    have hhonest := HonestInput.forsRoots (H := H) (parameter := (publicKeyOf H seed).parameter)
      (seed := seed) index
    have hroot : (fun κ => forsNodeH H (publicKeyOf H seed).parameter seed index κ forsHeight 0) =
        Completeness.rootValue (keccakOf H) (publicKeyOf H seed).parameter index seed := by
      funext κ
      rw [forsNodeH_eq]
      rfl
    refine Breaks.hashed _ _ _ hhonest
      (by rw [Short.rootsPayload_length, Short.rootsPayload_length]) ?_
      (hlog _ (hrun _ (Fors.rootsInput_mem _ _ index leaves opening))) ?_
    · intro heq
      rw [hroot] at heq
      exact hne (rootsPayload_injective heq)
    · rw [hroot]
      exact hout

end ForsCase

end leanSphincs.MultiUser.Core

end
