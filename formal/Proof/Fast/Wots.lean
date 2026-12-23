module

public import HashSigTools.Proof.Chains
public import HashSigTools.Proof.Chain20
public import HashSigTools.Proof.ShakeChains
public import HashSigTools.Proof.Chain8
public import Fast.Wots
public import Proof.Fast.Recover
public import Proof.Fast.Tree
public import Proof.Fast.Signature
public import Proof.Fast.Counter
public import Proof.Fast.Compression
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem chainTemplate_eq (P : Bytes) (layer tree leaf chainIndex : Nat) (hP : P.length = N) :
    withHeight (chainHeader P layer tree leaf) chainIndex =
      singleInit (chainPrefix P layer tree leaf chainIndex).toArray := by
  apply withHeight_eq
  simp [chainHead, treePrefix, hP, be_length, N]

private theorem chainPrefix_length (P : Bytes) (layer tree leaf chainIndex : Nat) (h : P.length = N) :
    (chainPrefix P layer tree leaf chainIndex).length = 38 := by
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
      ← chainStep_eq _ _ _ _ _ _ _ hP (writeNode_length node), readNode_writeNode, chainStep_mask]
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
  have hout (i : Nat) (hi : 20 ≤ i) : value[i]? = none :=
    List.getElem?_eq_none (by simpa only [h, N] using hi)
  simp (disch := decide) [readChainValue, popWord_eq, readNode, readWord, byte_list,
    List.getD_eq_getElem?_getD, List.getElem?_drop, hout]
  generalize value[16]?.getD 0 = a
  generalize value[17]?.getD 0 = b
  generalize value[18]?.getD 0 = c
  generalize value[19]?.getD 0 = d
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [BitVec.shiftLeft_eq']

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

theorem recoverNodes_eq (header : Packed) (ds : List Nat) (values : List Node) :
    recoverNodes header ds values = values.zipIdx.map fun (v, i) ↦
      chainNodesWith header i v (List.range' (ds.getD i 0) (W - 1 - ds.getD i 0)) := by
  unfold recoverNodes
  split
  · simp only [Recover.run_eq, List.getD_eq_getElem?_getD, List.getElem?_toArray]
    rfl
  · simp only [recoverFour, FastKeccak.Chain.recover_eq _ _ _ Chain20.run_eq, List.map_map,
      Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_toArray]
    rfl

theorem chunks_starts (input : Bytes) (groups : Nat) :
    chunks (hashes.shake256 input (groups * 80)) N =
      (ShakeChains.starts input groups).map writeNode := by
  change chunks (shake256 input (groups * 80)).toList N = _
  rw [← ShakeChains.starts_eq]
  generalize ShakeChains.starts input groups = xs
  induction xs with
  | nil => simp [chunks]
  | cons v vs ih =>
    rw [List.flatMap_cons, List.map_cons, ← ih]
    conv => lhs; rw [chunks.eq_def]
    rfl

theorem wotsPkNode_eq (P S : Bytes) (layer tree leaf : Nat) :
    writeNode (wotsPkNode P S layer tree leaf) = Gen.wotsPk hashes P S layer tree leaf := by
  unfold wotsPkNode Gen.wotsPk
  simp only [Gen.wotsSecrets, Gen.secrets, Bind.bind, Functor.map, Id.run]
  rw [show ∀ {α β : Type} (xs : List α) (f : α → Id β),
    (xs.mapM f : List β) = xs.map f from fun _ _ ↦ List.idRun_mapM]
  split
  · rename_i hp
    rw [compress_eq, List.flatMap_def, Chain8.endpoints_eq, ShakeChains.endpoints_eq,
      show V * N = V / 4 * 80 by decide, chunks_starts,
      List.zipIdx_map, List.map_map, List.map_map]
    congr 1
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨v, i⟩ _
    dsimp only [Function.comp, Prod.map, id]
    have h := chainNodes_eq P layer tree leaf i v 0 (W - 1) hp
    rw [Nat.sub_zero] at h
    exact h
  · rw [hashNode_eq]
    congr 1
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨v, i⟩ _
    exact chain_eq P v layer tree leaf i 0 (W - 1)

theorem wotsValues_eq (P S : Bytes) (layer tree leaf : Nat) (ds : List Nat) :
    wotsValues P S layer tree leaf ds =
      ((Id.run (Gen.wotsSecrets hashes P S layer tree leaf)).zipIdx.map fun (x, i) ↦
        Id.run (Gen.chain hashes P layer tree leaf i x 0 (ds.getD i 0))).flatten := by
  unfold wotsValues
  dsimp only
  split
  · rename_i hp
    simp only [Gen.wotsSecrets, Gen.secrets, Functor.map, Id.run]
    rw [show V * N = V / 4 * 80 by decide, chunks_starts, List.zipIdx_map,
      SignChains.run_eq, List.flatMap_def, List.map_map, List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨x, i⟩ _
    simp only [Function.comp_def, SignChains.finish, Prod.map, id, writeChainValue_eq,
      List.getD_eq_getElem?_getD, List.getElem?_toArray]
    exact chainNodes_eq P layer tree leaf i x 0 (ds.getD i 0) hp
  · rw [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨x, i⟩ _
    exact chain_eq P x layer tree leaf i 0 (ds.getD i 0)

attribute [local irreducible] Gen.wotsCounter Gen.wotsSecrets in
theorem wotsSign_eq (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    wotsSign P S layer tree leaf M = Gen.wotsSign hashes P S layer tree leaf M := by
  unfold wotsSign Gen.wotsSign
  simp only [wotsCounter_eq, Bind.bind, Pure.pure]
  rcases Gen.wotsCounter hashes P layer tree leaf M ATTEMPTS 0 with _ | ⟨counter, digits⟩
  · rfl
  · simp only [Option.bind, wotsValues_eq, Id.run]
    rw [show ∀ {α β : Type} (xs : List α) (f : α → Id β),
      (xs.mapM f : List β) = xs.map f from fun _ _ ↦ List.idRun_mapM]

end leanSphincs.Fast
