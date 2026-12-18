module

public import Fast.ViewVerify
public import Proof.Fast.Digest
public import Proof.Fast.Signature
public import Proof.Fast.Tree
public import Proof.Fast.VerifyCompression
public import Proof.Fast.VerifyHeader
public import Proof.Fast.Compression
public import Proof.Fast.Wots
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanSphincs.Fast

open Spec

/-- At the reference operations, the list driver is the reference verifier. -/
theorem driver_eq_reference {F : Type → Type} [Monad F] (H : Hashes F) (pk msg sig : Bytes) :
    Driver.verifyWith H List.length (fun xs n ↦ xs.take n) (fun xs n ↦ xs.drop n) id (· == ·)
      (Gen.verifyLayer H) (Gen.forsPkFromSig H) pk msg sig =
      Gen.verify H pk msg sig := by
  unfold Driver.verifyWith Driver.verifyDigest Gen.verify
  simp only [id]
  split
  · rfl
  · congr 1
    funext digest
    congr 1
    funext fors
    congr 1
    funext layer0
    cases layer0 with
    | none => rfl
    | some node0 =>
      dsimp only
      congr 1
      funext layer1
      cases layer1 with
      | none => rfl
      | some node1 =>
        dsimp only
        congr 1
        funext layer2
        cases layer2 with
        | none => rfl
        | some M =>
          change pure (M == _) = pure (decide (M = _))
          rw [beq_eq_decide]

namespace ViewVerify

open FastKeccak

private theorem mapM_id {α β : Type} (xs : List α) (f : α → Id β) :
    (xs.mapM f : List β) = xs.map f :=
  List.idRun_mapM

private theorem readNodes_eq (sig : Span) :
    readNodes sig = (sig.chunks N).map Span.node := by
  rw [readNodes, Span.chunks.eq_def]
  split
  · rfl
  · rw [readNodes_eq (sig.drop N)]
    rfl
termination_by sig.size
decreasing_by simp only [Span.drop, N]; omega

private theorem appendByte (head tail : Bytes) (i : Nat) :
    byte (head ++ tail).toArray i =
      if i < head.length then byte head.toArray i else byte tail.toArray (i - head.length) := by
  simp only [byte_list, List.getElem?_append]
  split <;> rfl

private theorem encodingBlock_mask (header : Packed) (n : Node) (a b c d : UInt8) :
    encodingBlock header ⟨n.lo, n.mid, n.hi &&& 0xFFFFFFFF⟩ a b c d = encodingBlock header n a b c d := by
  simp [encodingBlock, UInt64.and_assoc]

set_option maxHeartbeats 4000000 in
private theorem encodingBlock_eq (head value : Bytes) (a b c d : UInt8)
    (hh : head.length = 34) (hv : value.length = 20) :
    encodingBlock (singleInit head.toArray) (readNode value) a b c d =
      sparseInit (head ++ List.replicate 8 0 ++ value ++ [a, b, c, d]) := by
  have hd : (head ++ List.replicate 8 0 ++ value ++ [a, b, c, d]).length = 66 := by
    simp [hh, hv]
  have hout (i : Nat) (hi : 34 ≤ i) : head[i]? = none :=
    List.getElem?_eq_none (by omega)
  have vout (i : Nat) (hi : 20 ≤ i) : value[i]? = none :=
    List.getElem?_eq_none (by omega)
  rw [sparseInit_eq _ (by omega)]
  have hp := padSingle_byte (head ++ List.replicate 8 0 ++ value ++ [a, b, c, d]) (by omega)
  simp only [encodingBlock, readNode, singleInit, loadBlock, readWord, hp, hd,
    appendByte (head ++ List.replicate 8 0 ++ value), appendByte (head ++ List.replicate 8 0),
    appendByte head, List.length_append, List.length_replicate, hh, hv]
  simp (disch := decide) [byte_list, UInt64.or_assoc, hout, vout]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem wotsDigits_eq (P : Bytes) (layer tree leaf : Nat) (message : Node) (counter : Bytes) :
    wotsDigits P layer tree leaf message counter =
      digits P layer tree leaf (writeNode message) counter := by
  unfold wotsDigits
  split
  · rename_i a b c d
    split
    · rename_i hp
      have hh : (treePrefix P layer tree ENCODING leaf).length = 34 := by
        simp [treePrefix, hp, N, be_length]
      have hs : (P ++ adrs layer tree ENCODING leaf ++ writeNode message ++ [a,b,c,d]).length < 128 := by
        rw [List.length_append, List.length_append, writeNode_length]
        simp [adrs, hp, N, be_length]
      have h := encodingBlock_eq _ _ a b c d hh (writeNode_length message)
      rw [readNode_writeNode, encodingBlock_mask] at h
      have ha : P ++ adrs layer tree ENCODING leaf =
          treePrefix P layer tree ENCODING leaf ++ List.replicate 8 0 := by
        simp only [treePrefix, adrs, List.append_assoc]
        rfl
      dsimp only
      rw [verifyHeader_eq, h, digits, keccak256Short, ite_eq_left hs, ha]
    · rfl
  · rfl

private theorem wotsRoot_eq (P : Bytes) (layer tree leaf : Nat) (message : Node) (sig : Span)
    (hP : P.length = N) (hs : sig.size = 4 + V * N) :
    (wotsRoot P layer tree leaf message sig).map writeNode =
      Gen.wotsPkFromSig hashes P layer tree leaf (writeNode message) sig.toBytes := by
  unfold wotsRoot Gen.wotsPkFromSig
  rw [wotsDigits_eq, Span.take_toBytes, digits_eq, readNodes_eq, verifyHeader_eq, ← chainHead, ← chainHeader]
  change (if _ then none else some (VerifyCompression.wotsAt _ _ _ _ _)).map writeNode = (if _ then none else _)
  split
  · rfl
  · rw [Option.map_some, VerifyCompression.wotsAt_eq, compress_eq, List.flatMap_def, recoverNodes_eq]
    change some (Gen.th hashes P (adrs layer tree WOTS_PK leaf) _) =
      some (Gen.th hashes P (adrs layer tree WOTS_PK leaf) (List.flatten (List.mapM (m := Id) _ _)))
    rw [mapM_id]
    congr 2
    rw [← Span.drop_toBytes, ← Span.chunks_toBytes, List.zipIdx_map, List.zipIdx_map]
    simp only [List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨part, i⟩ hp
    dsimp only [Function.comp, Prod.map, id]
    have hl := Span.chunk_size (sig.drop 4) N V (by decide)
      (by change sig.size - 4 = V * N; omega) part (List.fst_mem_of_mem_zipIdx hp)
    rw [← chainNodes, chainNodes_eq _ _ _ _ _ _ _ _ hP, Span.writeNode_node _ hl]

private theorem foldClimb_eq (P : Bytes) (layer tree kind keypair leaf : Nat)
    (indexAt : Nat → Nat → Nat) (steps : List (Span × Nat)) (node : Node)
    (hP : P.length = N) (hs : ∀ entry ∈ steps, entry.1.size = N) :
    writeNode (steps.foldl (fun node (sibling, z) ↦
      let index := indexAt (z + 1) (leaf / 2 ^ (z + 1))
      let header := singleInit (treePrefix P layer tree kind keypair).toArray
      if leaf / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node sibling.node
      else parentHash header (z + 1) index sibling.node node) node) =
    (steps.map (fun (sibling, z) ↦ (sibling.toBytes, z))).foldlM
      (fun value (sibling, z) ↦ Gen.th hashes P
        (adrs layer tree kind keypair (z + 1) (indexAt (z + 1) (leaf / 2 ^ (z + 1))))
        (if leaf / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) (writeNode node) := by
  induction steps generalizing node with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨sibling, z⟩
    rw [List.foldl_cons, List.map_cons, List.foldlM_cons]
    have hlo := writeNode_length node
    have hhi : sibling.toBytes.length = N := by
      rw [Span.toBytes_length]
      exact hs ⟨sibling, z⟩ (by simp)
    rw [ih _ (fun entry he ↦ hs _ (List.mem_cons_of_mem _ he))]
    congr 1
    dsimp only
    rw [Span.node_eq]
    split <;> rename_i h
    · have he := parentHash_eq P (writeNode node) sibling.toBytes layer tree kind keypair (z + 1) (indexAt (z + 1) (leaf / 2 ^ (z + 1))) hP hlo hhi
      rw [readNode_writeNode, parentHash_mask_left] at he
      simpa only [h, ↓reduceIte] using he
    · have he := parentHash_eq P sibling.toBytes (writeNode node) layer tree kind keypair (z + 1) (indexAt (z + 1) (leaf / 2 ^ (z + 1))) hP hhi hlo
      rw [readNode_writeNode, parentHash_mask_right] at he
      simpa only [h, ↓reduceIte] using he

private theorem climb_eq (P : Bytes) (layer tree kind keypair leaf : Nat) (node : Node)
    (indexAt : Nat → Nat → Nat) (path : Span) (count : Nat)
    (hP : P.length = N) (hs : path.size = count * N) :
    writeNode (climb (singleInit (treePrefix P layer tree kind keypair).toArray)
      indexAt leaf node (path.chunks N)) =
      Gen.climb (fun z i x ↦ Gen.th hashes P (adrs layer tree kind keypair z (indexAt z i)) x)
        (writeNode node) leaf (Spec.chunks path.toBytes N) := by
  rw [climb, Gen.climb, ← Span.chunks_toBytes, List.zipIdx_map]
  apply foldClimb_eq _ _ _ _ _ _ _ _ _ hP
  intro entry he
  exact Span.chunk_size path N count (by decide) hs _ (List.fst_mem_of_mem_zipIdx he)

private theorem openFors_eq (P : Bytes) (tree keypair c s : Nat) (opening : Span)
    (hP : P.length = N) (ho : opening.size = (A + 1) * N) :
    writeNode (climb (singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray)
      (forsIndex c) s
      (chainStep (withHeight (singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray) 0)
        (opening.take N).node (forsIndex c 0 s)) ((opening.drop N).chunks N)) =
      (do
        let node := Gen.forsNode hashes P tree keypair c
        let leafHash ← node 0 s (opening.toBytes.take N)
        Gen.climb node leafHash s (Spec.chunks (opening.toBytes.drop N) N) : Id Bytes) := by
  have htake : (opening.take N).toBytes.length = N := by
    rw [Span.toBytes_length]
    change min opening.size N = N
    rw [ho]
    decide
  rw [climb_eq _ _ _ _ _ _ _ _ _ A hP (by change opening.size - N = A * N; rw [ho]; decide)]
  rw [Span.node_eq, leafHash_eq _ _ _ _ _ _ _ _ hP htake, Span.take_toBytes, Span.drop_toBytes]
  rfl

private theorem forsClimb8_eq (header : Packed) (xs : Eight Opening) (z n : Nat)
    (nodes : Eight Node) :
    forsClimb8 header xs z n nodes =
      xs.zipWith (fun x v ↦ forsClimb header x z n v) nodes := by
  induction n generalizing z nodes with
  | zero => rfl
  | succ n ih =>
    rw [forsClimb8, ih, hashEight_eq]
    rfl

private theorem openingRoots8_eq (header : Packed) (xs : Eight Opening) :
    openingRoots8 header xs = xs.map (openingRoot header) := by
  rw [openingRoots8, forsClimb8_eq, hashEight_eq]
  rfl

private theorem openingRoots_eq (header : Packed) (xs : List Opening) :
    openingRoots header xs = xs.map (openingRoot header) := by
  induction xs using openingRoots.induct header with
  | case1 a b c d e f g h rest ih =>
    rw [openingRoots, openingRoots8_eq, ih]
    rfl
  | case2 rest h => rw [openingRoots.eq_2 _ _ h]

private theorem drop_drop (v : Span) (i j : Nat) :
    (v.drop i).drop j = v.drop (i + j) := by
  simp only [Span.drop]
  congr 1 <;> omega

private theorem forsClimb_eq (header : Packed) (s c : Nat) (opening : Span)
    (z n : Nat) (node : Node) (ho : opening.size = (z + 1 + n) * N) :
    forsClimb header ((s, opening), c) z n node =
      (((opening.drop ((z + 1) * N)).chunks N).zipIdx z).foldl (fun node (sibling, i) ↦
        let index := forsIndex c (i + 1) (s / 2 ^ (i + 1))
        if s / 2 ^ i % 2 = 0 then parentHash header (i + 1) index node sibling.node
        else parentHash header (i + 1) index sibling.node node) node := by
  induction n generalizing z node with
  | zero =>
    have h : (opening.drop ((z + 1) * N)).size = 0 := by simp [Span.drop, ho]
    rw [Span.chunks.eq_def, ite_eq_left h]
    rfl
  | succ n ih =>
    have h : (opening.drop ((z + 1) * N)).size ≠ 0 := by
      simp only [Span.drop, ho, Nat.add_mul, Nat.succ_mul, N]
      omega
    rw [Span.chunks.eq_def, ite_eq_right h]
    change _ = ((_ :: _).zipIdx z).foldl _ node
    rw [List.zipIdx_cons, List.foldl_cons, drop_drop]
    change _ = List.foldl _ _ (((opening.drop ((z + 1) * N + N)).chunks N).zipIdx (z + 1))
    rw [← Nat.succ_mul,
      ← ih (z + 1) _ (by rw [ho]; congr 1; omega)]
    rw [forsClimb]
    dsimp only [forsLevel, forsParentBlock]
    split <;> rfl

private theorem openingRoot_eq (header : Packed) (s c : Nat) (opening : Span)
    (ho : opening.size = (A + 1) * N) :
    openingRoot header ((s, opening), c) =
      climb header (forsIndex c) s
        (chainStep (withHeight header 0) (opening.take N).node (forsIndex c 0 s))
        ((opening.drop N).chunks N) := by
  rw [openingRoot, forsClimb_eq _ _ _ _ _ _ _ (by rw [Nat.add_comm (0 + 1)]; exact ho)]
  rfl

private theorem forsRoot_eq (P : Bytes) (tree keypair : Nat) (indices : List Nat) (sig : Span)
    (hP : P.length = N) (hs : sig.size = K * ((A + 1) * N)) :
    writeNode (forsRoot P tree keypair indices sig) =
    Gen.forsPkFromSig hashes P tree keypair indices sig.toBytes := by
  unfold forsRoot Gen.forsPkFromSig
  dsimp only
  rw [verifyHeader_eq, VerifyCompression.forsAt_eq, compress_eq, List.flatMap_def, openingRoots_eq]
  change Gen.th hashes P (adrs 0 tree FORS_ROOTS keypair) _ =
    Gen.th hashes P (adrs 0 tree FORS_ROOTS keypair) (List.flatten (List.mapM (m := Id) _ _))
  rw [mapM_id]
  congr 1
  rw [← Span.chunks_toBytes, List.zip_map_right, List.zipIdx_map]
  simp only [List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨⟨s, opening⟩, c⟩ hp
  have hm := List.fst_mem_of_mem_zipIdx hp
  have ho := Span.chunk_size sig ((A + 1) * N) K (by decide) hs opening (List.of_mem_zip hm).2
  dsimp only [Function.comp, Prod.map, id]
  rw [openingRoot_eq _ _ _ _ ho]
  exact openFors_eq _ _ _ _ _ _ hP ho

private theorem climbPath_fold (header : Packed) (leaf z : Nat) (node : Node) (path : Span) :
    climbPath header z (leaf / 2 ^ z) node path =
      ((path.chunks N).zipIdx z).foldl (fun value (sibling, i) ↦
        let parent := leaf / 2 ^ (i + 1)
        if leaf / 2 ^ i % 2 = 0 then parentHash header (i + 1) parent value sibling.node
        else parentHash header (i + 1) parent sibling.node value) node := by
  rw [climbPath, Span.chunks.eq_def]
  split
  · rfl
  · simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact climbPath_fold header leaf (z + 1) _ (path.drop N)
termination_by path.size
decreasing_by simp only [Span.drop, N]; omega

private theorem climbPath_eq (header : Packed) (leaf : Nat) (node : Node) (path : Span) :
    climbPath header 0 leaf node path =
      climb header (fun _ i ↦ i) leaf node (path.chunks N) := by
  simpa only [Nat.pow_zero, Nat.div_one, climb] using climbPath_fold header leaf 0 node path

attribute [local irreducible] wotsRoot Gen.wotsPkFromSig climb Gen.climb in
set_option maxHeartbeats 300000 in
private theorem layerRoot_eq (P : Bytes) (index layer : Nat) (message : Node) (sig : Span)
    (height : Nat) (hP : P.length = N) (hs : sig.size = 4 + V * N + height * N) :
    (layerRoot P index layer message sig).map writeNode =
      Gen.verifyLayer hashes P index layer (writeNode message) sig.toBytes := by
  unfold layerRoot Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  have htake : (sig.take (4 + V * N)).size = 4 + V * N := by
    change min sig.size (4 + V * N) = 4 + V * N
    omega
  have hw := wotsRoot_eq P layer tree leaf message _ hP htake
  rw [Span.take_toBytes] at hw
  simp only [Bind.bind, Pure.pure, Functor.map]
  rw [← hw]
  cases wotsRoot P layer tree leaf message (sig.take (4 + V * N)) with
  | none => rfl
  | some node =>
    change some (writeNode (climbPath _ 0 _ node _)) = some (Gen.climb (F := Id) _ (writeNode node) _ _)
    rw [verifyHeader_eq, climbPath_eq, climb_eq P layer tree TREE 0 leaf node _ _ height hP (by
      change sig.size - (4 + V * N) = height * N
      omega), Span.drop_toBytes]
    rfl

private theorem node_beq (left right : Node) :
    (left.lo == right.lo && left.mid == right.mid &&
      (left.hi &&& 0xFFFFFFFF) == (right.hi &&& 0xFFFFFFFF)) =
      (writeNode left == writeNode right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [writeNode, writeNode, h1, h2, ← maskBytes left.hi, h3, maskBytes]
  · intro h
    have e := readNode_congr h
    simp only [Node20.mk.injEq] at e
    exact ⟨⟨e.1, e.2.1⟩, e.2.2⟩

attribute [local irreducible] layerRoot forsRoot Gen.verifyLayer Gen.forsPkFromSig Gen.digest in
set_option maxHeartbeats 400000 in
theorem verify_eq (pk msg : Bytes) (sig : Span) :
    verify pk msg sig = Id.run (Gen.verify hashes pk msg sig.toBytes) := by
  rw [← driver_eq_reference hashes pk msg sig.toBytes]
  unfold verify Driver.verifyWith Driver.verifyDigest
  simp only [id]
  rw [Span.toBytes_length]
  by_cases hv : pk.length ≠ 2 * N ∨ msg.length ≠ MSG_LEN ∨ sig.size ≠ SIG
  · simp only [hv, ↓reduceIte]
    rfl
  · have hsize : pk.length = 2 * N ∧ msg.length = MSG_LEN ∧ sig.size = SIG := by
      rw [not_or, not_or] at hv
      exact ⟨Classical.not_not.mp hv.1, Classical.not_not.mp hv.2.1, Classical.not_not.mp hv.2.2⟩
    clear hv
    have hP : (pk.take N).length = N := by simp [hsize.1, N]
    have hr : writeNode (Span.ofBytes (pk.drop N)).node = pk.drop N := by
      rw [Span.writeNode_node, Span.ofBytes_toBytes]
      rw [← Span.toBytes_length, Span.ofBytes_toBytes, List.length_drop, hsize.1]
      decide
    have hF : ((sig.drop N).take (K * (A + 1) * N)).size = K * ((A + 1) * N) := by
      change min (sig.size - N) (K * (A + 1) * N) = _
      rw [hsize.2.2]
      decide
    let s0 := sig.drop (N + K * (A + 1) * N)
    let s1 := s0.drop (4 + V * N + 5 * N)
    let s2 := s1.drop (4 + V * N + 5 * N)
    have h0 : (s0.take (4 + V * N + 5 * N)).size = 4 + V * N + 5 * N := by
      change min (sig.size - (N + K * (A + 1) * N)) (4 + V * N + 5 * N) = _
      rw [hsize.2.2]
      decide
    have h1 : (s1.take (4 + V * N + 5 * N)).size = 4 + V * N + 5 * N := by
      change min (sig.size - (N + K * (A + 1) * N) - (4 + V * N + 5 * N)) _ = _
      rw [hsize.2.2]
      decide
    have h2 : s2.size = 4 + V * N + 20 * N := by
      change sig.size - (N + K * (A + 1) * N) - (4 + V * N + 5 * N) - (4 + V * N + 5 * N) = _
      rw [hsize.2.2]
      decide
    simp only [Fast.digest_eq, hsize.1, hsize.2.1, hsize.2.2, ne_self_iff_false, or_self, ↓reduceIte, Span.take_toBytes]
    generalize Gen.digest hashes (sig.toBytes.take N) (pk.take N) (pk.drop N) msg = d
    rcases d with ⟨index, indices⟩
    simp only [Bind.bind, Pure.pure, Id.run]
    have hf := forsRoot_eq (pk.take N) (position index 0).1 (position index 0).2 indices _ hP hF
    rw [Span.take_toBytes, Span.drop_toBytes] at hf
    rw [← hf]
    let nodeF := forsRoot (pk.take N) (position index 0).1 (position index 0).2 indices
      ((sig.drop N).take (K * (A + 1) * N))
    have hl0 := layerRoot_eq (pk.take N) index 0 nodeF _ 5 hP h0
    rw [Span.take_toBytes, Span.drop_toBytes] at hl0
    rw [← hl0]
    cases layerRoot (pk.take N) index 0 nodeF (s0.take (4 + V * N + 5 * N)) with
    | none => rfl
    | some node0 =>
      simp only [Option.map_some]
      have hl1 := layerRoot_eq (pk.take N) index 1 node0 _ 5 hP h1
      rw [Span.take_toBytes, Span.drop_toBytes, Span.drop_toBytes] at hl1
      rw [← hl1]
      cases layerRoot (pk.take N) index 1 node0 (s1.take (4 + V * N + 5 * N)) with
      | none => rfl
      | some node1 =>
        simp only [Option.map_some]
        have hl2 := layerRoot_eq (pk.take N) index 2 node1 _ 20 hP h2
        rw [Span.drop_toBytes, Span.drop_toBytes, Span.drop_toBytes] at hl2
        rw [← hl2]
        cases layerRoot (pk.take N) index 2 node1 s2 with
        | none => rfl
        | some node2 =>
          simp only [Option.map_some]
          rw [rootMatches, node_beq, hr]

end ViewVerify
end leanSphincs.Fast
