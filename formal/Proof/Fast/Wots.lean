module

public import Fast.Wots
public import Proof.Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

theorem digits_eq (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) :
    digits P layer tree leaf M counter = Gen.digits hashes P layer tree leaf M counter := by
  simp only [digits, Gen.digits, Nat.shiftRight_eq_div_pow, Bind.bind, Pure.pure, Functor.map, Id.run]

theorem wotsCounter_eq (P : Bytes) (layer tree leaf : Nat) (M : Bytes) (attempts counter : Nat) :
    wotsCounter P layer tree leaf M attempts counter = Gen.wotsCounter hashes P layer tree leaf M attempts counter := by
  induction attempts generalizing counter with
  | zero => rfl
  | succ attempts ih =>
    simp only [wotsCounter, Gen.wotsCounter, digits_eq, Bind.bind, Pure.pure, ih]

theorem chainTemplate_eq (P : Bytes) (layer tree leaf chainIndex : Nat) :
    chainTemplate P layer tree leaf chainIndex = singleInit (chainPrefix P layer tree leaf chainIndex).toArray := by
  unfold chainTemplate singleInit
  dsimp only
  congr 1
  funext offset
  split
  · rfl
  · rename_i h
    have hz (k : Nat) : byte (chainPrefix P layer tree leaf chainIndex).toArray (offset + k) = 0 :=
      byte_outside _ _ (by rw [List.size_toArray] at h; omega)
    simp [readWord, hz]
    exact (hz 0).symm

private theorem chainPrefix_length (P : Bytes) (layer tree leaf chainIndex : Nat) (h : P.length = N) :
    (chainPrefix P layer tree leaf chainIndex).length = 36 := by
  simp [chainPrefix, h, be_length, N]

private theorem chainPrefix_append (P value : Bytes) (layer tree leaf chainIndex step : Nat) :
    chainPrefix P layer tree leaf chainIndex ++ be 4 step ++ value =
      P ++ adrs layer tree CHAIN leaf chainIndex step ++ value := by
  simp [chainPrefix, adrs, List.append_assoc]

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
    rw [chainNodes, chainTemplate_eq]
    exact foldChain_eq P layer tree leaf chainIndex hP _ node

/-- The fast chain implements the reference for arbitrary parameters and byte strings. -/
theorem chain_eq (P value : Bytes) (layer tree leaf chainIndex start stop : Nat) :
    chain P layer tree leaf chainIndex value start stop =
      Gen.chain hashes P layer tree leaf chainIndex value start stop := by
  unfold chain
  split
  · rename_i h
    unfold Gen.chain
    generalize (List.range' start (stop - start)) = steps
    cases steps with
    | nil => rfl
    | cons step steps =>
      dsimp only [chainNodes, List.foldl_cons]
      rw [chainTemplate_eq]
      rw [List.foldlM_cons, foldChain_eq _ _ _ _ _ h.1,
        chainStep_eq _ _ _ _ _ _ _ h.1 h.2]
      rfl
  · rfl

theorem wotsPkNode_eq (P S : Bytes) (layer tree leaf : Nat) :
    writeNode (wotsPkNode P S layer tree leaf) = Gen.wotsPk hashes P S layer tree leaf := by
  unfold wotsPkNode Gen.wotsPk
  rw [hashNode_eq]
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
