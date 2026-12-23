module

public import Fast.Signing
public import Proof.Fast.Parallel
public import Proof.Fast.ForsTree
public import Proof.Fast.Fors8
public import Proof.Fast.Search
public import Proof.Fast.LeafSource

@[expose] public section

namespace leanSphincs.Fast

open Spec FastKeccak

@[simp] theorem PreparedKey.toSecretKey_ofSecretKey (key : SecretKey) :
    (ofSecretKey key).toSecretKey = key := by
  cases key
  simp [toSecretKey, ofSecretKey, List.map_map, Function.comp_def]

private theorem mapM_id {α β : Type} (xs : List α) (f : α → Id β) :
    (xs.mapM f : List β) = xs.map f :=
  List.idRun_mapM

private theorem wotsLevels_eq (P S : Bytes) (layer tree height : Nat) (parallel : Bool)
    (hP : P.length = N) :
    writeLevels (wotsLevels P S layer tree height parallel) =
      Gen.merkle (Gen.treeNode hashes P layer tree) height
        ((List.range (2 ^ height)).map fun j ↦ Gen.wotsPk hashes P S layer tree j) := by
  unfold wotsLevels
  rw [funext (LeafBatch.generateTree_eq P S layer tree),
    show LeafBatch.generate P S layer tree = List.map (wotsPkNode P S layer tree) from
    funext (LeafBatch.generate_eq P S layer tree)]
  have h := parallelMap_eq (wotsPkNode P S layer tree) (List.range (2 ^ height)) (wotsChunkSize height)
  unfold parallelMap at h
  dsimp only
  rw [h, ite_self]
  rw [merkleNodes_eq _ _ (fun z i l r ↦ treeParent_eq P layer tree z i l r hP)]
  simp only [List.map_map, Function.comp_def, wotsPkNode_eq]

private theorem shake_length (data : Bytes) (length : Nat) :
    (Id.run (hashes.shake256 data length)).length = length := by
  exact Vector.length_toList

attribute [local irreducible] wotsLevels Gen.merkle Gen.secrets Gen.wotsPk in
theorem prepareUsing_eq (parallel : Bool) (seed : Bytes) (height : Nat) :
    (prepareUsing parallel seed height).map id PreparedKey.toSecretKey =
      Id.run (Gen.keygen hashes seed height) := by
  unfold prepareUsing Gen.keygen
  simp only [Bind.bind, Pure.pure, Id.run, mapM_id]
  have hs := shake_length (TAG ++ List.replicate 8 0 ++ be 1 height ++ adrs 0 0 KEYS ++ seed) (N + 32)
  generalize hashes.shake256 (TAG ++ List.replicate 8 0 ++ be 1 height ++ adrs 0 0 KEYS ++ seed) (N + 32) = material at hs ⊢
  let P := material.take N
  have hP : P.length = N := by
    change (material.take N).length = N
    rw [List.length_take]
    change material.length = N + 32 at hs
    rw [hs]
    omega
  rw [← wotsLevels_eq P seed 2 0 height parallel hP]
  by_cases hh : height < 20 <;>
    simp only [hh, ↓reduceIte, Prod.map, id, PreparedKey.toSecretKey, nodeAt_eq, writeLevels,
      List.map_map, Array.toList_map, Function.comp_def] <;> rfl

theorem prepare_eq (seed : Bytes) (height : Nat) :
    (prepare seed height).map id PreparedKey.toSecretKey = Id.run (Gen.keygen hashes seed height) :=
  prepareUsing_eq (height ≥ 20) seed height

private theorem forsLevels_eq (P : Bytes) (tree keypair c : Nat) (xs : List Node)
    (hP : P.length = N) :
    let header := singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray
    writeLevels (merkleNodes
      (forsParentLevel header c)
      A ((xs.zipIdx.map fun (v, i) ↦ chainStep (withHeight header 0) v (c * 2 ^ A + i)).toArray)) =
      Gen.merkle (Gen.forsNode hashes P tree keypair c) A
        ((xs.map writeNode).zipIdx.map fun x ↦ Gen.forsNode hashes P tree keypair c 0 x.2 x.1) := by
  dsimp only
  rw [merkleNodes_eq (forsParentLevel (singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray) c)
    _ (fun z i l r ↦ forsParent_eq P tree keypair c z i l r hP)]
  simp only [List.zipIdx_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨v, j⟩ _
  have h := leafHash_eq P (writeNode v) 0 tree FORS_TREE keypair 0 (forsIndex c 0 j)
    hP (writeNode_length v)
  rw [readNode_writeNode, chainStep_mask] at h
  exact h

private def forsMaterial (input : Bytes) : List Bytes :=
  chunks (hashes.shake256 input (2 ^ A * N)) N

private def referenceForsOpening (P : Bytes) (tree keypair c s : Nat)
    (secrets : List Bytes) : Bytes × Bytes :=
  let node := Gen.forsNode hashes P tree keypair c
  let leaves := secrets.zipIdx.map fun x ↦ node 0 x.2 x.1
  let levels := Id.run (Gen.merkle node A leaves)
  let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
  ((levels.getD A []).getD 0 [], secrets.getD s [] ++ path.flatten)

attribute [local irreducible] hashes Gen.forsNode Gen.merkle merkleNodes writeNode
  ShakeChains.starts Fors.single in
private theorem forsSigningOpening_eq (P : Bytes) (tree keypair c s : Nat)
    (input : Bytes) (hP : P.length = N) :
    forsSigningOpening c s (singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray)
      (Fors.single 15 (Fors.initial input)) =
      referenceForsOpening P tree keypair c s (forsMaterial input) := by
  unfold forsSigningOpening referenceForsOpening forsMaterial
  simp only [Fors.treeOpening_eq, Fors.opening, Fors.row, Id.run, nodeAt_eq]
  rw [show 2 ^ A * N = 2 ^ A / 4 * 80 by decide, chunks_starts,
    Fors.secret_eq, Fors.leaves_eq, Fors.single_initial, forsLevels_eq P tree keypair c _ hP]

private theorem referenceForsOpening_eq (P : Bytes) (tree keypair c s : Nat)
    (secrets : List Bytes) (roots sig : Bytes) :
    (roots ++ (referenceForsOpening P tree keypair c s secrets).1,
      sig ++ (referenceForsOpening P tree keypair c s secrets).2) =
      Id.run (do
        let node := Gen.forsNode hashes P tree keypair c
        let leaves ← secrets.zipIdx.mapM fun (x, j) ↦ node 0 j x
        let levels ← Gen.merkle node A leaves
        let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
        pure (roots ++ (levels.getD A []).getD 0 [], sig ++ secrets.getD s [] ++ path.flatten)) := by
  simp only [referenceForsOpening, Id.run, Bind.bind, Pure.pure, mapM_id, List.append_assoc]

private theorem collect_eq (header : Packed) (xs : List Fors.Material) (roots sig : Bytes) :
    let openings := xs.map (forsEntry header)
    (roots ++ (openings.map Prod.fst).flatten, sig ++ (openings.map Prod.snd).flatten) =
      xs.foldl (forsSigningStep header) (roots, sig) := by
  induction xs generalizing roots sig with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, forsSigningStep, ← ih]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]

private theorem openings_eq (parallel : Bool) (header : Packed) (input : Nat → Bytes)
    (xs : List Fors.Entry) :
    forsOpenings parallel header input xs =
      (xs.map fun x ↦ (x, Fors.single 15 (Fors.initial (input x.2)))).foldl
        (forsSigningStep header) ([], []) := by
  rw [← collect_eq]
  cases parallel <;>
  simp only [forsOpenings, runParallel_eq, forsSingle_eq, Fors.mapDerived_eq _ _ (forsBatch_eq header),
    List.map_map, List.nil_append, Function.comp_def, Bool.false_eq_true, ↓reduceIte]

attribute [local irreducible] hashes Gen.forsNode Gen.secrets Gen.merkle forsSigningOpening in
private theorem forsSigningStep_eq (P : Bytes) (tree keypair : Nat) (hP : P.length = N)
    (input : Nat → Bytes)
    (acc : Bytes × Bytes) (entry : Nat × Nat) :
    forsSigningStep
      (FastKeccak.singleInit (treePrefix P 0 tree FORS_TREE keypair).toArray) acc
      (entry, Fors.single 15 (Fors.initial (input entry.2))) =
      (do
        let (roots, sig) := acc
        let (s, c) := entry
        let node := Gen.forsNode hashes P tree keypair c
        let sk := forsMaterial (input c)
        let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
        let levels ← Gen.merkle node A leaves
        let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
        pure (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten) : Id _) := by
  rcases acc with ⟨roots, sig⟩
  rcases entry with ⟨s, c⟩
  unfold forsSigningStep forsEntry
  dsimp only
  rw [forsSigningOpening_eq _ _ _ _ _ _ hP]
  exact referenceForsOpening_eq P tree keypair c s (forsMaterial (input c)) roots sig

private def referenceForsSignWith (P : Bytes) (tree keypair : Nat) (indices : List Nat)
    (derive : Nat → Id (List Bytes)) : Bytes × Bytes := Id.run do
  let (roots, sig) ← indices.zipIdx.foldlM (fun (roots, sig) (s, c) ↦ do
    let node := Gen.forsNode hashes P tree keypair c
    let sk ← derive c
    let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
    let levels ← Gen.merkle node A leaves
    let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    pure (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten)) (([] : Bytes), ([] : Bytes))
  let key ← Gen.th hashes P (adrs 0 tree FORS_ROOTS keypair) roots
  pure (key, sig)

attribute [local irreducible] hashes Gen.th Gen.merkle forsSigningStep in
private theorem forsSignWith_eq (parallel : Bool) (P : Bytes) (tree keypair : Nat)
    (indices : List Nat) (input : Nat → Bytes) (hP : P.length = N) :
    forsSignWith parallel P tree keypair indices input =
      referenceForsSignWith P tree keypair indices (fun c ↦ forsMaterial (input c)) := by
  unfold forsSignWith referenceForsSignWith
  simp only [Id.run, Bind.bind, Pure.pure, hashNode_eq]
  have foldl_id {α β : Type} (xs : List α) (f : β → α → Id β) (init : β) :
      (xs.foldlM f init : β) = xs.foldl f init := List.idRun_foldlM
  rw [foldl_id, openings_eq, List.foldl_map]
  congr 2 <;> congr 1 <;> congr 1
  all_goals
    funext acc entry
    exact forsSigningStep_eq P tree keypair hP input acc entry

attribute [local irreducible] hashes Gen.merkle referenceForsSignWith forsSignWith in
theorem forsSign_eq (P S : Bytes) (tree keypair : Nat) (indices : List Nat)
    (parallel : Bool) :
    forsSign P S tree keypair indices parallel = Gen.forsSign hashes P S tree keypair indices := by
  unfold forsSign
  split
  · rfl
  · rename_i h
    rw [forsSignWith_eq _ _ _ _ _ _ (Classical.not_not.mp h)]
    unfold referenceForsSignWith Gen.forsSign
    rfl

attribute [local irreducible] LeafBatch.generate LeafBatch.run8 wotsPkNode merkleNodes in
theorem wotsOpening_eq (P S : Bytes) (layer tree leaf : Nat) :
    wotsOpening P S layer tree leaf =
      let levels := wotsLevels P S layer tree 5 false
      (nodeAt levels 5 0,
        ((List.range 5).map fun z ↦ nodeAt levels z ((leaf / 2 ^ z).xor 1)).flatten) := by
  change _ = Fors.opening (treeParentLevel P layer tree) (fun z ↦ (leaf / 2 ^ z).xor 1) 5
    (LeafBatch.generateTree P S layer tree (List.range (2 ^ 5))).toArray
  rfl

/-- Four tasks of eight leaves give the 32 leaves in order. -/
theorem wotsOpening_parallel (P S : Bytes) (layer tree leaf : Nat) :
    wotsOpening P S layer tree leaf true = wotsOpening P S layer tree leaf := by
  unfold wotsOpening
  simp only [↓reduceIte, Bool.false_eq_true, runParallel_eq, List.map_map, Function.comp_def,
    LeafBatch.generate_eq]
  have h : (List.map (fun x ↦ List.map (wotsPkNode P S layer tree) (List.range' (8 * x) 8))
      (List.range 4)).flatten = (List.range 32).map (wotsPkNode P S layer tree) := by
    rw [show (List.range 32) = ((List.range 4).map fun q ↦ List.range' (8 * q) 8).flatten by decide,
      List.map_flatten, List.map_map]
    rfl
  rw [h]

theorem forsSign_parallel (P S : Bytes) (tree keypair : Nat) (indices : List Nat) :
    forsSign P S tree keypair indices true = forsSign P S tree keypair indices := by
  rw [forsSign_eq, forsSign_eq]

private theorem lower_opening (P S : Bytes) (layer tree leaf : Nat) (hl : layer < 2) :
    wotsOpening P S layer tree leaf =
      let h := LAYERS.getD layer 0
      let levels := wotsLevels P S layer tree h false
      (nodeAt levels h 0,
        ((List.range h).map fun z ↦ nodeAt levels z ((leaf / 2 ^ z).xor 1)).flatten) := by
  have height : LAYERS.getD layer 0 = 5 := by
    rcases (show layer = 0 ∨ layer = 1 by omega) with rfl | rfl <;> rfl
  rw [height]
  exact wotsOpening_eq _ _ _ _ _

attribute [local irreducible] wotsOpening wotsLevels Gen.merkle Gen.wotsPk Gen.wotsSign in
private theorem signLower_eq (key : SecretKey) (index layer : Nat) (message : Bytes) :
    signLower key index layer message = Gen.signLayer hashes key index layer message := by
  unfold signLower
  split
  · rfl
  · rename_i h
    have hP : key.P.length = N := Classical.not_not.mp (fun hn ↦ h (Or.inl hn))
    have hl : layer < 2 := by omega
    unfold Gen.signLayer
    rcases position index layer with ⟨tree, leaf⟩
    simp only [lower_opening _ _ _ _ _ hl, Bind.bind, Pure.pure, wotsSign_eq, hl, ↓reduceIte, mapM_id]
    generalize Gen.wotsSign hashes key.P key.S layer tree leaf message = output
    cases output with
    | none => rfl
    | some sig =>
      simp only [Option.bind, nodeAt_eq, wotsLevels_eq _ _ _ _ _ _ hP]

private theorem topPath_eq (key : PreparedKey) (leaf : Nat) :
    key.topPath leaf =
      ((List.range key.b).map fun z ↦ (key.toSecretKey.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []).flatten := by
  unfold PreparedKey.topPath PreparedKey.toSecretKey
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases key.kept[z]? <;> simp

private theorem randomizer_seedKey (key : PreparedKey) (m : Bytes) (attempts R : Nat) :
    Gen.randomizer hashes key.seedKey m attempts R = Gen.randomizer hashes key.toSecretKey m attempts R := by
  induction attempts generalizing R with
  | zero => rfl
  | succ attempts ih =>
    simp only [Gen.randomizer, PreparedKey.seedKey, PreparedKey.toSecretKey]
    generalize Gen.digest hashes (be N R) key.P key.root m = d
    rcases d with ⟨index, indices⟩
    simp only [Bind.bind, Pure.pure]
    by_cases h : (position index 2).2 < 2 ^ key.b
    · simp [h]
    · simpa only [PreparedKey.seedKey, PreparedKey.toSecretKey, h, ↓reduceIte] using ih ((R + 1) % 2 ^ (8 * N))

private theorem lower_signLayer (key : PreparedKey) (index layer : Nat) (M : Bytes) (hl : layer < 2) :
    Gen.signLayer hashes key.seedKey index layer M = Gen.signLayer hashes key.toSecretKey index layer M := by
  simp only [Gen.signLayer, PreparedKey.seedKey, PreparedKey.toSecretKey, hl, ↓reduceIte]

attribute [local irreducible] Gen.wotsSign Gen.wotsPk Gen.merkle in
private theorem signTop_eq (key : PreparedKey) (index : Nat) (message : Bytes) :
    (signTop key index message).map (fun sig ↦ (sig, key.root)) =
      Gen.signLayer hashes key.toSecretKey index 2 message := by
  unfold signTop Gen.signLayer
  rcases position index 2 with ⟨tree, leaf⟩
  have hp : key.toSecretKey.P = key.P := rfl
  have hs : key.toSecretKey.S = key.S := rfl
  have hb : key.toSecretKey.b = key.b := rfl
  have hr : key.toSecretKey.root = key.root := rfl
  have hsur : key.toSecretKey.surrogates = key.surrogates := rfl
  simp only [Bind.bind, Pure.pure, hp, hs, hb, hr, hsur, Nat.lt_irrefl, ↓reduceIte, topPath_eq, wotsSign_eq]
  cases Gen.wotsSign hashes key.P key.S 2 tree leaf message <;> rfl

attribute [local irreducible] hashes Gen.randomizer Gen.forsSign Gen.signLayer signTop in
set_option maxHeartbeats 400000 in
theorem signPrepared_eq (key : PreparedKey) (m : Bytes) :
    signPrepared key m = Id.run (Gen.sign hashes key.toSecretKey m) := by
  unfold signPrepared Gen.sign
  have hp : key.toSecretKey.P = key.P := rfl
  have hs : key.toSecretKey.S = key.S := rfl
  have hprf : key.toSecretKey.prf = key.prf := rfl
  simp only [hp, hs, hprf, randomizer_eq, randomizer_seedKey, forsSign_eq, signLower_eq, lower_signLayer _ _ 0 _ (by decide),
    lower_signLayer _ _ 1 _ (by decide), Bind.bind, Pure.pure, Id.run]
  by_cases hm : m.length ≠ MSG_LEN
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    generalize hashes.keccak256 (key.prf ++ key.P ++ FRAME ++ m) = output
    rcases Gen.randomizer hashes key.toSecretKey m ATTEMPTS (toNat (output.take N)) with _ | ⟨R, index, indices⟩
    · rfl
    dsimp only
    generalize Gen.forsSign hashes key.P key.S (position index 0).1 (position index 0).2 indices = fors
    rcases fors with ⟨M, fors⟩
    dsimp only
    rcases Gen.signLayer hashes key.toSecretKey index 0 M with _ | ⟨s0, M0⟩
    · rfl
    dsimp only
    rcases Gen.signLayer hashes key.toSecretKey index 1 M0 with _ | ⟨s1, M1⟩
    · rfl
    dsimp only
    rw [← signTop_eq]
    cases signTop key index M1 <;> rfl

private theorem signLower_fast (key : SecretKey) (index layer : Nat) (message : Bytes)
    (hP : key.P.length = N) (hl : layer < 2) :
    signLower key index layer message =
      (wotsSign key.P key.S layer (position index layer).1 (position index layer).2 message).map
        fun w ↦ (w ++ (wotsOpening key.P key.S layer (position index layer).1 (position index layer).2).2,
          (wotsOpening key.P key.S layer (position index layer).1 (position index layer).2).1) := by
  unfold signLower
  rw [ite_eq_right (by omega)]
  generalize position index layer = p
  rcases p with ⟨tree, leaf⟩
  dsimp only
  cases wotsSign key.P key.S layer tree leaf message <;> rfl

/-- Running the layers as tasks gives the signature of signing one layer after another. -/
theorem signParallel_signPrepared (key : PreparedKey) (m : Bytes) :
    signParallel key m = signPrepared key m := by
  unfold signParallel
  by_cases h : m.length ≠ MSG_LEN ∨ key.P.length ≠ N
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]
    have hm : m.length = MSG_LEN := by omega
    have hP : key.seedKey.P.length = N := by simp only [PreparedKey.seedKey]; omega
    unfold signPrepared
    simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
    generalize randomizer key.seedKey m ATTEMPTS _ = r
    rcases r with _ | ⟨R, index, indices⟩
    · rfl
    dsimp only
    unfold signLayers layerJobs layerJob
    simp only [forsSign_parallel, wotsOpening_parallel]
    simp only [signLower_fast _ _ _ _ hP (by decide : 0 < 2), signLower_fast _ _ _ _ hP (by decide : 1 < 2)]
    generalize forsSign key.P key.S (position index 0).1 (position index 0).2 indices = fors
    rcases fors with ⟨M, fors⟩
    simp only [Task.spawn, ite_true, show (1 : Nat) = 0 ↔ False by decide, ite_false,
      PreparedKey.seedKey]
    generalize wotsOpening key.P key.S 0 (position index 0).1 (position index 0).2 = o0
    generalize wotsOpening key.P key.S 1 (position index 1).1 (position index 1).2 = o1
    cases wotsSign key.P key.S 0 (position index 0).1 (position index 0).2 M with
    | none => rfl
    | some w0 =>
      simp only [Option.map_some]
      cases wotsSign key.P key.S 1 (position index 1).1 (position index 1).2 o0.1 with
      | none => rfl
      | some w1 =>
        simp only [Option.map_some]
        cases signTop key index o1.1 with
        | none => rfl
        | some t => simp [List.append_assoc]

theorem signParallel_eq (key : PreparedKey) (m : Bytes) :
    signParallel key m = Id.run (Gen.sign hashes key.toSecretKey m) := by
  rw [signParallel_signPrepared, signPrepared_eq]

end leanSphincs.Fast
