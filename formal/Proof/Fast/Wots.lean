module

public import Fast.Wots
public import Proof.Fast.Nodes

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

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
  foldChain_eq P layer tree leaf chainIndex hP _ node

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
      rw [List.foldlM_cons, foldChain_eq _ _ _ _ _ h.1,
        chainStep_eq _ _ _ _ _ _ _ h.1 h.2]
      rfl
  · rfl

end leanSphincs.Fast
