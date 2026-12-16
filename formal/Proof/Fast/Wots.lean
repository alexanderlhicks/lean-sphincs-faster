module

public import HashSigTools.Proof.Four
public import Fast.Wots
public import Proof.Fast.Tree
public import Proof.Fast.Counter

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem chainTemplate_eq (P : Bytes) (layer tree leaf chainIndex : Nat) (hP : P.length = N) :
    withHeight (chainHeader P layer tree leaf) chainIndex =
      singleInit (chainPrefix P layer tree leaf chainIndex).toArray := by
  apply withHeight_eq
  simp [chainHead, treePrefix, hP, be_length, N]

private theorem chainPrefix_length (P : Bytes) (layer tree leaf chainIndex : Nat) (h : P.length = N) :
    (chainPrefix P layer tree leaf chainIndex).length = 36 := by
  simp [chainPrefix, chainHead, treePrefix, h, be_length, N]

private theorem chainPrefix_append (P value : Bytes) (layer tree leaf chainIndex step : Nat) :
    chainPrefix P layer tree leaf chainIndex ++ be 4 step ++ value =
      P ++ adrs layer tree CHAIN leaf chainIndex step ++ value := by
  simp [chainPrefix, chainHead, treePrefix, adrs, List.append_assoc]

private theorem chainStep_eq (P value : Bytes) (layer tree leaf chainIndex step : Nat)
    (hP : P.length = N) (hv : value.length = N) :
    writeNode (chainStep (singleInit (chainPrefix P layer tree leaf chainIndex).toArray)
      (readNode value) step) = Gen.th hashes P (adrs layer tree CHAIN leaf chainIndex step) value := by
  have hh := chainPrefix_length P layer tree leaf chainIndex hP
  unfold chainStep
  rw [chainBlock_eq _ _ _ hh hv, writeNode_digest]
  change (Keccak.digestBytes (singleDigest (_ ++ be 4 step ++ value))).take N = _
  rw [chainPrefix_append]
  have hs : (P ++ adrs layer tree CHAIN leaf chainIndex step ++ value).length < Keccak.rate := by
    simp [hP, hv, adrs, be_length, N, Keccak.rate]
  simp only [Gen.th, hashes, digestBytes_eq, keccak256Short_eq, ← singleDigest_eq _ hs]
  rfl

private theorem foldChain_eq (P : Bytes) (layer tree leaf chainIndex : Nat) (hP : P.length = N)
    (steps : List Nat) (node : Node) :
    writeNode (steps.foldl (chainStep (singleInit (chainPrefix P layer tree leaf chainIndex).toArray)) node) =
      steps.foldlM (fun value step ↦ Gen.th hashes P (adrs layer tree CHAIN leaf chainIndex step) value)
        (writeNode node) := by
  induction steps generalizing node with
  | nil => rfl
  | cons step steps ih =>
    rw [List.foldl_cons, List.foldlM_cons,
      ← chainStep_eq _ _ _ _ _ _ _ hP (writeNode_length node), readNode_writeNode]
    exact ih _

theorem chainNodes_eq (P : Bytes) (layer tree leaf chainIndex : Nat) (node : Node)
    (start stop : Nat) (hP : P.length = N) :
    writeNode (chainNodes P layer tree leaf chainIndex node (List.range' start (stop - start))) =
      Gen.chain hashes P layer tree leaf chainIndex (writeNode node) start stop :=
  by
    rw [chainNodes, chainNodesWith, chainTemplate_eq P layer tree leaf chainIndex hP]
    exact foldChain_eq P layer tree leaf chainIndex hP _ node

theorem readChainValue_eq (value : Bytes) (h : value.length = N) :
    readChainValue value = readNode value := by
  have hout (i : Nat) (hi : 18 ≤ i) : value[i]? = none :=
    List.getElem?_eq_none (by simpa only [h, N] using hi)
  simp (disch := decide) [readChainValue, popWord_eq, readNode, readWord, byte_list,
    List.getD_eq_getElem?_getD, List.getElem?_drop, hout]

theorem writeChainValue_eq (node : Node) : writeChainValue node = writeNode node := rfl

/-- The fast chain implements the reference for arbitrary parameters and byte strings. -/
theorem chain_eq (P value : Bytes) (layer tree leaf chainIndex start stop : Nat) :
    chain P layer tree leaf chainIndex value start stop =
      Gen.chain hashes P layer tree leaf chainIndex value start stop := by
  unfold chain chainWith
  split
  · rename_i h
    unfold Gen.chain
    generalize (List.range' start (stop - start)) = steps
    cases steps with
    | nil => rfl
    | cons step steps =>
      dsimp only
      rw [writeChainValue_eq, readChainValue_eq value h.2]
      dsimp only [chainNodesWith, List.foldl_cons]
      rw [chainTemplate_eq P layer tree leaf chainIndex h.1]
      rw [List.foldlM_cons, foldChain_eq _ _ _ _ _ h.1,
        chainStep_eq _ _ _ _ _ _ _ h.1 h.2]
      rfl
  · rfl

private theorem chainSteps4_eq (templates : Four Packed) (nodes : Four Node) (steps : List Nat) :
    chainSteps4 templates nodes steps =
      templates.zipWith (fun t v ↦ steps.foldl (chainStep t) v) nodes := by
  induction steps generalizing nodes with
  | nil => rfl
  | cons step steps ih =>
    unfold chainSteps4 at *
    rw [List.foldl_cons, ih]
    dsimp only
    rw [permute4_eq]
    rfl

theorem pkChains4_eq (header : Packed) (P : Bytes) (layer tree leaf : Nat) (xs : Four (Bytes × Nat)) :
    pkChains4 header P layer tree leaf xs = xs.map (pkChain header P layer tree leaf) := by
  unfold pkChains4
  split
  · rename_i h
    obtain ⟨hp, ha, hb, hc, hd⟩ := h
    simp only [chainSteps4_eq, Four.map, Four.zipWith, pkChain, chainWith, hp, ha, hb, hc, hd,
      and_self, ↓reduceIte]
    rfl
  · rfl

theorem wotsPkNode_eq (P S : Bytes) (layer tree leaf : Nat) :
    writeNode (wotsPkNode P S layer tree leaf) = Gen.wotsPk hashes P S layer tree leaf := by
  unfold wotsPkNode Gen.wotsPk
  dsimp only
  rw [mapInFours_eq _ _ (pkChains4_eq _ P layer tree leaf), hashNode_eq]
  simp only [Bind.bind, Id.run]
  congr 1
  apply congrArg List.flatten
  rw [show ∀ {α β : Type} (xs : List α) (f : α → Id β),
    (xs.mapM f : List β) = xs.map f from fun _ _ ↦ List.idRun_mapM]
  apply List.map_congr_left
  rintro ⟨x, i⟩ _
  exact chain_eq P x layer tree leaf i 0 (W - 1)

attribute [local irreducible] Gen.wotsCounter Gen.wotsSecrets in
theorem wotsSign_eq (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    wotsSign P S layer tree leaf M = Gen.wotsSign hashes P S layer tree leaf M := by
  unfold wotsSign Gen.wotsSign
  simp only [wotsCounter_eq, Id.run, Bind.bind, Pure.pure]
  rcases Gen.wotsCounter hashes P layer tree leaf M ATTEMPTS 0 with _ | ⟨counter, digits⟩
  · rfl
  · simp only [Option.bind]
    congr 2
    apply congrArg List.flatten
    rw [show ∀ {α β : Type} (xs : List α) (f : α → Id β),
      (xs.mapM f : List β) = xs.map f from fun _ _ ↦ List.idRun_mapM]
    apply List.map_congr_left
    rintro ⟨x, i⟩ _
    exact chain_eq P x layer tree leaf i 0 (digits.getD i 0)

end leanSphincs.Fast
