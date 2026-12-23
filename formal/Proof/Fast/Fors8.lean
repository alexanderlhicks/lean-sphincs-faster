module

public import Fast.Signing
public import Proof.Fast.ForsTree
public import HashSigTools.Proof.Leaf8
public import HashSigTools.Proof.Chain20
public import HashSigTools.Proof.Squeeze8
public import Proof.Fast.Subtree

@[expose] public section

namespace leanSphincs.Fast.Fors8

open Spec FastKeccak FastKeccak.Chain8 FastKeccak.Leaf8

/-- One lane of `leafWide`. -/
def leafOr (t : Packed) (i : Nat) (x : Node) : Packed :=
  { t with
    a04 := t.a04 ||| Chain20.stepHigh i
    a05 := t.a05 ||| Chain20.stepLow i ||| (x.lo <<< 16)
    a06 := (x.lo >>> 48) ||| (x.mid <<< 16)
    a07 := (x.mid >>> 48) ||| ((x.hi &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000 }

/-- One lane of `parentWide`. -/
def parentOr (t : Packed) (i : Nat) (x y : Node) : Packed :=
  { t with
    a04 := t.a04 ||| Chain20.stepHigh i
    a05 := t.a05 ||| Chain20.stepLow i ||| (x.lo <<< 16)
    a06 := (x.lo >>> 48) ||| (x.mid <<< 16)
    a07 := (x.mid >>> 48) ||| ((x.hi &&& 0xFFFFFFFF) <<< 16) ||| (y.lo <<< 48)
    a08 := (y.lo >>> 16) ||| (y.mid <<< 48)
    a09 := (y.mid >>> 16) ||| ((y.hi &&& 0xFFFFFFFF) <<< 48)
    a10 := ((y.hi &&& 0xFFFFFFFF) >>> 16) ||| 0x10000 }

theorem lane_leafWide (t : Eight.Wide) (i : Nat) (x : Nodes8) (k : Nat) (hk : k < 8) :
    Eight.lane (leafWide t i x) k = leafOr (Eight.lane t k) i (x.get k) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem lane_parentWide (t : Eight.Wide) (i : Nat) (x y : Nodes8) (k : Nat) (hk : k < 8) :
    Eight.lane (parentWide t i x y) k = parentOr (Eight.lane t k) i (x.get k) (y.get k) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem lane_templates (header : Packed) (bases : Nat → Nat) (k : Nat) (hk : k < 8) :
    Eight.lane (templates header bases) k = base header (bases k) := by
  rw [templates, Eight.lane_interleave _ _ hk, Eight.get_ofFn _ _ hk]

theorem step_or {m i : Nat} (h : i < 2 ^ m) (c : Nat) :
    Chain20.stepHigh (c * 2 ^ m + i) = Chain20.stepHigh (c * 2 ^ m) ||| Chain20.stepHigh i ∧
    Chain20.stepLow (c * 2 ^ m + i) = Chain20.stepLow (c * 2 ^ m) ||| Chain20.stepLow i := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt h, Chain20.stepHigh_or, Chain20.stepLow_or]
  exact ⟨rfl, rfl⟩

theorem leafOr_base (header : Packed) {m i : Nat} (h : i < 2 ^ m) (c : Nat) (x : Node) :
    leafOr (base header (c * 2 ^ m)) i x = Chain20.chainBlock header (c * 2 ^ m + i) x := by
  obtain ⟨h1, h2⟩ := step_or h c
  simp only [leafOr, base, Chain20.chainBlock, h1, h2, UInt64.or_assoc]

theorem parentOr_base (header : Packed) {m i : Nat} (h : i < 2 ^ m) (c : Nat) (x y : Node) :
    parentOr (base header (c * 2 ^ m)) i x y = parentBlock header (c * 2 ^ m + i) x y := by
  obtain ⟨h1, h2⟩ := step_or h c
  simp only [parentOr, base, parentBlock, h1, h2, UInt64.or_assoc]

theorem hash_lane (w : Eight.Wide) (k : Nat) (hk : k < 8) :
    (lastNodes (Eight.permuteWide w)).get k = digestNode (permute (Eight.lane w k)) := by
  rw [lastNodes_lane _ _ hk, lane_permuteWide _ _ hk]

theorem leafRow_lane (header : Packed) (c : Nat → Nat) (m : Nat) (secrets : Array Nodes8)
    (hs : secrets.size ≤ 2 ^ m) (k : Nat) (hk : k < 8) :
    (leafRow (templates header fun j ↦ c j * 2 ^ m) secrets).map (·.get k) =
      ((secrets.toList.map (·.get k)).zipIdx.map fun (v, i) ↦
        Chain20.chainStep header v (c k * 2 ^ m + i)).toArray := by
  apply Array.ext
  · simp [leafRow]
  · intro i h1 h2
    simp only [leafRow, Array.getElem_map, Array.getElem_mapIdx, List.getElem_toArray,
      List.getElem_map, List.getElem_zipIdx, Array.getElem_toList]
    rw [hash_lane _ _ hk, lane_leafWide _ _ _ _ hk, lane_templates _ _ _ hk,
      leafOr_base header (by simp [leafRow] at h1; omega), Nat.zero_add, Chain20.chainStep]

theorem zero_get (k : Nat) (hk : k < 8) : zero.get k = ⟨0, 0, 0⟩ := ofLanes_get _ _ hk

theorem getD_lane (low : Array Nodes8) (j k : Nat) (hk : k < 8) :
    (low.map (·.get k)).getD j ⟨0, 0, 0⟩ = (low.getD j zero).get k := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases low[j]? <;> simp [zero_get _ hk]

theorem parentRow_lane (header : Packed) (c : Nat → Nat) (m : Nat) (low : Array Nodes8)
    (hs : low.size / 2 ≤ 2 ^ m) (k : Nat) (hk : k < 8) :
    (parentRow (templates header fun j ↦ c j * 2 ^ m) low).map (·.get k) =
      (parentLevel ⟨header, c k * 2 ^ m⟩ (low.map (·.get k))).toArray := by
  rw [parentLevel_eq]
  apply Array.ext
  · simp [parentRow]
  · intro i h1 h2
    simp only [parentRow, Array.getElem_map, Array.getElem_ofFn, List.getElem_toArray,
      List.getElem_map, List.getElem_range, ParentLevel.block, getD_lane _ _ _ hk]
    rw [hash_lane _ _ hk, lane_parentWide _ _ _ _ _ hk, lane_templates _ _ _ hk,
      parentOr_base header (by simp [parentRow] at h1; omega)]

theorem merkle_lane (level : Nat → Eight.Wide) (lv : Nat → ParentLevel) (k : Nat)
    (leaves : Array Nodes8) (h : Nat)
    (H : ∀ z < h, ∀ low : Array Nodes8, low.size = leaves.size / 2 ^ z →
      (parentRow (level (z + 1)) low).map (·.get k) =
        (parentLevel (lv (z + 1)) (low.map (·.get k))).toArray) :
    (merkle level h leaves).map (·.map (·.get k)) = merkleNodes lv h (leaves.map (·.get k)) ∧
      ((merkle level h leaves).getLastD #[]).size = leaves.size / 2 ^ h := by
  induction h with
  | zero => simp [merkle, merkleNodes]
  | succ h ih =>
    obtain ⟨e, sz⟩ := ih fun z hz ↦ H z (by omega)
    have hl : (merkleNodes lv h (leaves.map (·.get k))).getLastD #[] =
        ((merkle level h leaves).getLastD #[]).map (·.get k) := by
      rw [← e, List.getLastD_eq_getLast?, List.getLast?_map, List.getLastD_eq_getLast?]
      cases (merkle level h leaves).getLast? <;> simp
    refine ⟨?_, ?_⟩
    · rw [merkle, merkleNodes, List.map_append, e, hl, List.map_singleton, H h (by omega) _ sz]
    · simp only [merkle, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.getD_some, parentRow, Array.size_ofFn]
      rw [List.getLastD_eq_getLast?] at sz
      rw [sz, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem nodeAt_lane (levels : List (Array Nodes8)) (k z i : Nat) :
    nodeAt levels k z i = Fast.nodeAt (levels.map (·.map (·.get k))) z i := by
  simp only [nodeAt, Fast.nodeAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases levels[z]? <;> simp [Array.getElem?_map, Option.map_map, Function.comp_def]

theorem secrets_length (n : Nat) (w : Eight.Wide) : (secrets n w).length = 68 * n + 4 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [secrets, Squeeze8.rows17, List.length_cons, ih]; omega

set_option maxRecDepth 16384 in
theorem secrets_lane (n : Nat) (w : Eight.Wide) (k : Nat) (hk : k < 8) :
    (secrets n w).map (·.get k) = Fors.nodes (Fors.single n (Eight.lane w k)) := by
  induction n generalizing w with
  | zero => rw [secrets, Squeeze8.rows4_lane _ _ _ hk]; rfl
  | succ n ih =>
    simp only [secrets]
    rw [Squeeze8.rows17_lane _ _ _ _ _ _ _ _ _ _ _ _ hk, ih]
    simp only [lane_permuteWide _ _ hk]
    rfl

theorem nodeAt_secret (xs : List Node) (s : Nat) :
    Fast.nodeAt [xs.toArray] 0 s = (xs.map writeNode).getD s [] := by
  simp [Fast.nodeAt, List.getD_eq_getElem?_getD, List.getElem?_map]

private theorem half_le {z : Nat} (hz : z < A) : 2 ^ A / 2 ^ z / 2 ≤ 2 ^ (A - (z + 1)) := by
  have hA : A = 10 := rfl
  rw [hA] at hz ⊢
  match z, hz with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

theorem openings_get (header : Packed) (es : Eight Fors.Entry) (states : Eight Packed)
    (k : Nat) (hk : k < 8) :
    (openings header es states).get k = forsEntry header (es.get k, Fors.single 15 (states.get k)) := by
  have hs : (secrets 15 (Eight.interleave states)).toArray.size = 2 ^ A := by
    rw [List.size_toArray, secrets_length]; rfl
  have hsec := secrets_lane 15 (Eight.interleave states) k hk
  rw [Eight.lane_interleave _ _ hk] at hsec
  have hleaves := leafRow_lane (withHeight header 0) (fun j ↦ (es.get j).2) A
    (secrets 15 (Eight.interleave states)).toArray (by omega) k hk
  rw [List.toList_toArray, hsec] at hleaves
  have hlow : (secrets 15 (Eight.interleave states)).toArray.map (·.get k) =
      (Fors.nodes (Fors.single 15 (states.get k))).toArray := by
    rw [List.map_toArray, hsec]
  rcases hy : es.get k with ⟨s, c⟩
  unfold openings forsEntry forsSigningOpening
  dsimp only
  rw [Eight.get_ofFn _ _ hk, Fors.treeOpening_eq]
  simp only [hy, Fors.opening, Fors.row, Fors.leaves_eq, Nat.sub_zero, Fors.secret_eq]
  simp only [hy] at hleaves
  have hsize : (leafRow (templates (withHeight header 0) fun j ↦ (es.get j).2 * 2 ^ A)
      (secrets 15 (Eight.interleave states)).toArray).size = 2 ^ A := by
    simp only [leafRow, Array.size_mapIdx]; exact hs
  have hH : ∀ z < A, ∀ low : Array Nodes8, low.size = (leafRow (templates (withHeight header 0)
      fun j ↦ (es.get j).2 * 2 ^ A) (secrets 15 (Eight.interleave states)).toArray).size / 2 ^ z →
      (parentRow ((fun z ↦ templates (withHeight header z) fun j ↦ (es.get j).2 * 2 ^ (A - z))
        (z + 1)) low).map (·.get k) =
        (parentLevel (forsParentLevel header c (z + 1)) (low.map (·.get k))).toArray := by
    intro z hz low hlow
    have := parentRow_lane (withHeight header (z + 1)) (fun j ↦ (es.get j).2) (A - (z + 1)) low
      (by rw [hlow, hsize]; exact half_le hz) k hk
    simp only [hy] at this
    exact this
  have key := (merkle_lane (fun z ↦ templates (withHeight header z) fun j ↦ (es.get j).2 * 2 ^ (A - z))
    (forsParentLevel header c) k _ A hH).1
  rw [hleaves] at key
  simp only [nodeAt_lane, key, List.map_cons, List.map_nil, hlow, nodeAt_secret]

/-! ### One tree as eight subtrees -/

/-- Leaf `i` of a full tree over `secrets`. -/
def leafOf (header : Packed) (c : Nat) (secrets : Array Node) (i : Nat) : Node :=
  Chain20.chainStep (withHeight header 0) (secrets.getD i ⟨0, 0, 0⟩) (c * 2 ^ A + i)

private theorem base_split {z : Nat} (hz : z ≤ A - 3) (c k : Nat) :
    (8 * c + k) * 2 ^ (A - 3 - z) = c * 2 ^ (A - z) + k * 2 ^ (A - 3 - z) := by
  rw [Nat.add_mul, show A - z = (A - 3 - z) + 3 by have : A = 10 := rfl; omega, Nat.pow_add,
    show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm (2 ^ (A - 3 - z)) 8, ← Nat.mul_assoc,
    Nat.mul_comm c 8]

private theorem bound {m z j : Nat} (hz : z ≤ m) (hj : j < 2 ^ (m - z)) : (j + 1) * 2 ^ z ≤ 2 ^ m :=
  calc (j + 1) * 2 ^ z ≤ 2 ^ (m - z) * 2 ^ z := Nat.mul_le_mul_right _ hj
  _ = 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel hz]

private theorem half_sub {z : Nat} (hz : z < A - 3) :
    2 ^ (A - 3) / 2 ^ z / 2 ≤ 2 ^ (A - 3 - (z + 1)) := by
  have hA : A = 10 := rfl
  rw [hA] at hz ⊢
  match z, hz with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide

theorem getD_map_lane (levels : List (Array Nodes8)) (k z j : Nat) :
    ((levels.map (·.map (·.get k))).getD z #[])[j]? = ((levels.getD z #[])[j]?).map (·.get k) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases levels[z]? <;> simp [Array.getElem?_map]

section Single

variable (header : Packed) (c : Nat) (secrets : Array Node)

/-- The leaves of subtree `k`. -/
def subLeaves (k : Nat) : Array Node :=
  ((List.range (2 ^ (A - 3))).map fun j ↦ leafOf header c secrets (k * 2 ^ (A - 3) + j)).toArray

theorem subtrees_lane (k : Nat) (hk : k < 8) :
    (subtrees header c secrets).map (·.map (·.get k)) =
      merkleNodes (subtreeLevel (forsParentLevel header c) (A - 3) k) (A - 3)
        (subLeaves header c secrets k) := by
  unfold subtrees
  dsimp only
  simp only [Nat.sub_zero]
  have hleaves := leafRow_lane (withHeight header 0) (fun k ↦ 8 * c + k) (A - 3)
    (Array.ofFn (n := 2 ^ (A - 3)) fun j ↦
      Nodes8.ofLanes fun k ↦ secrets.getD (k * 2 ^ (A - 3) + j) ⟨0, 0, 0⟩) (by simp) k hk
  have hsize : (leafRow (templates (withHeight header 0) fun k ↦ (8 * c + k) * 2 ^ (A - 3))
      (Array.ofFn (n := 2 ^ (A - 3)) fun j ↦
        Nodes8.ofLanes fun k ↦ secrets.getD (k * 2 ^ (A - 3) + j) ⟨0, 0, 0⟩)).size = 2 ^ (A - 3) := by
    simp [leafRow]
  have H : ∀ z < A - 3, ∀ low : Array Nodes8, low.size =
      (leafRow (templates (withHeight header 0) fun k ↦ (8 * c + k) * 2 ^ (A - 3))
        (Array.ofFn (n := 2 ^ (A - 3)) fun j ↦
          Nodes8.ofLanes fun k ↦ secrets.getD (k * 2 ^ (A - 3) + j) ⟨0, 0, 0⟩)).size / 2 ^ z →
      (parentRow ((fun z ↦ templates (withHeight header z) fun k ↦ (8 * c + k) * 2 ^ (A - 3 - z))
        (z + 1)) low).map (·.get k) =
        (parentLevel (subtreeLevel (forsParentLevel header c) (A - 3) k (z + 1))
          (low.map (·.get k))).toArray := by
    intro z hz low hlow
    rw [parentRow_lane (withHeight header (z + 1)) (fun k ↦ 8 * c + k) (A - 3 - (z + 1)) low
      (by rw [hlow, hsize]; exact half_sub hz) k hk]
    simp only [subtreeLevel, forsParentLevel, base_split (show z + 1 ≤ A - 3 by omega)]
  have key := (merkle_lane (fun z ↦ templates (withHeight header z) fun k ↦ (8 * c + k) * 2 ^ (A - 3 - z))
    (subtreeLevel (forsParentLevel header c) (A - 3) k) k _ (A - 3) H).1
  rw [hleaves] at key
  rw [key]
  refine congrArg (merkleNodes _ (A - 3)) ?_
  unfold subLeaves
  refine congrArg List.toArray ?_
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Array.getElem_toList,
      Array.getElem_ofFn, ofLanes_get _ _ hk, leafOf]
    have e := base_split (z := 0) (Nat.zero_le _) c k
    simp only [Nat.sub_zero] at e
    rw [e, Nat.zero_add, Nat.add_assoc]

theorem subLeaves_size (k : Nat) : (subLeaves header c secrets k).size = 2 ^ (A - 3) := by
  simp [subLeaves]

theorem subLeaves_getD (k i : Nat) (hi : i < 2 ^ (A - 3)) :
    (subLeaves header c secrets k).getD i ⟨0, 0, 0⟩ =
      leafOf header c secrets (k * 2 ^ (A - 3) + i) := by
  simp [subLeaves, Array.getD, hi]

/-- Node `j` of level `z` of subtree `k` is node `k * 2 ^ (A - 3 - z) + j` of the full tree. -/
theorem subtrees_get (k : Nat) (hk : k < 8) (z j : Nat) (hz : z ≤ A - 3)
    (hj : j < 2 ^ (A - 3 - z)) :
    (((subtrees header c secrets).getD z #[])[j]?).map (·.get k) =
      some (treeNode (forsParentLevel header c) (leafOf header c secrets) z
        (k * 2 ^ (A - 3 - z) + j)) := by
  rw [← getD_map_lane, subtrees_lane header c secrets k hk,
    (merkleNodes_get _ _ _ z hz).2 j (by rw [subLeaves_size, Nat.pow_div hz (by decide)]; exact hj),
    treeNode_subtree _ _ (A - 3) k z hz j]
  refine congrArg some ?_
  exact treeNode_congr _ _ _ (2 ^ (A - 3)) (fun i hi ↦ subLeaves_getD header c secrets k i hi)
    z j (bound hz hj)

end Single

/-- The three levels above the subtree roots. -/
theorem top_node (header : Packed) (c : Nat) (secrets : Array Node) (z j : Nat) (hz : z ≤ 3)
    (hj : j < 2 ^ (3 - z)) :
    Fast.nodeAt (merkleNodes (fun z ↦ (⟨withHeight header (z + (A - 3)),
        c * 2 ^ (A - (z + (A - 3)))⟩ : ParentLevel)) 3
      (Array.ofFn (n := 8) fun k ↦ (((subtrees header c secrets).getD (A - 3) #[]).getD 0 zero).get k))
      z j =
      writeNode (treeNode (forsParentLevel header c) (leafOf header c secrets) (z + (A - 3)) j) := by
  rw [nodeAt_tree _ _ _ _ _ hz (by
    rw [Array.size_ofFn, show 8 = 2 ^ 3 from rfl, Nat.pow_div hz (by decide)]; exact hj),
    treeNode_top]
  refine congrArg writeNode ?_
  refine treeNode_congr _ _ _ (2 ^ 3) (fun i hi ↦ ?_) z j (bound hz hj)
  have h := subtrees_get header c secrets i hi (A - 3) 0 (Nat.le_refl _) (by decide)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some,
    Array.getD_eq_getD_getElem?]
  cases hr : ((subtrees header c secrets).getD (A - 3) #[])[0]? with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; exact h

/-- The levels of the full tree, as the specification builds them. -/
theorem full_node (header : Packed) (c : Nat) (xs : List Node) (hs : xs.length = 2 ^ A)
    (z j : Nat) (hz : z ≤ A) (hj : j < 2 ^ (A - z)) :
    Fast.nodeAt (merkleNodes (forsParentLevel header c) A
      (List.map (fun x ↦ chainStep (withHeight header 0) x.fst (c * 2 ^ A + x.snd))
        xs.zipIdx).toArray) z j =
      writeNode (treeNode (forsParentLevel header c) (leafOf header c xs.toArray) z j) := by
  rw [nodeAt_tree _ _ _ _ _ hz (by
    simp only [List.size_toArray, List.length_map, List.length_zipIdx, hs]
    rw [Nat.pow_div hz (by decide)]; exact hj)]
  refine congrArg writeNode ?_
  refine treeNode_congr _ _ _ (2 ^ A) (fun i hi ↦ ?_) z j (bound hz hj)
  simp [Array.getD, hs, hi, leafOf, Chain20.chainStep]

private theorem pick_lt {s z : Nat} (hs : s < 2 ^ A) (hz : z < A) : (s / 2 ^ z).xor 1 < 2 ^ (A - z) := by
  refine Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega))
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos z), ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hz)]
  exact hs

theorem nodeAt_of_get {levels : List (Array Nodes8)} {k z j : Nat} {n : Node}
    (h : ((levels.getD z #[])[j]?).map (·.get k) = some n) : nodeAt levels k z j = writeNode n := by
  unfold nodeAt
  cases hx : (levels.getD z #[])[j]? <;> simp_all

/-- The opening of one tree from its subtrees in lanes is the specification's opening. -/
theorem single_eq (header : Packed) (s c : Nat) (groups : List (Four Node)) (hsA : s < 2 ^ A)
    (hs : (Fors.nodes groups).toArray.size = 2 ^ A) :
    single header s c (Fors.nodes groups).toArray = forsEntry header ((s, c), groups) := by
  unfold forsEntry forsSigningOpening
  dsimp only
  rw [Fors.treeOpening_eq]
  simp only [Fors.opening, Fors.row, Fors.leaves_eq, Fors.secret_eq]
  rw [List.size_toArray] at hs
  unfold single
  dsimp only
  have hr : List.range A = List.range (A - 3) ++ (List.range 3).map ((A - 3) + ·) := by
    rw [← List.range_add]; rfl
  rw [hr, List.map_append, List.map_map]
  have hA : A = 10 := rfl
  refine Prod.ext ?_ ?_
  · exact (top_node header c _ 3 0 (Nat.le_refl _) (by decide)).trans
      (full_node header c _ hs A 0 (Nat.le_refl _) (by decide)).symm
  · dsimp only
    have hlen : s < (Fors.nodes groups).length := hs ▸ hsA
    have hsec : (List.map writeNode (Fors.nodes groups)).getD s [] =
        writeNode ((Fors.nodes groups).toArray.getD s ⟨0, 0, 0⟩) := by
      simp [List.getD_eq_getElem?_getD, Array.getD, hlen]
    rw [hsec]
    refine congrArg (writeNode _ ++ ·) (congrArg List.flatten (congr (congrArg HAppend.hAppend ?_) ?_))
    · apply List.map_congr_left
      intro z hz
      rw [List.mem_range] at hz
      have hJ := pick_lt hsA (show z < A by omega)
      have hm : 2 ^ (A - z) = 8 * 2 ^ (A - 3 - z) := by
        rw [show A - z = (A - 3 - z) + 3 by omega, Nat.pow_add, Nat.mul_comm]
      have hk : (s / 2 ^ z).xor 1 / 2 ^ (A - 3 - z) < 8 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hm]; exact hJ
      have h := subtrees_get header c (Fors.nodes groups).toArray _ hk z
        ((s / 2 ^ z).xor 1 % 2 ^ (A - 3 - z)) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))
      rw [Nat.div_add_mod'] at h
      rw [full_node header c _ hs z _ (by omega) hJ]
      exact nodeAt_of_get h
    · apply List.map_congr_left
      intro z hz
      rw [List.mem_range] at hz
      have h := pick_lt (z := z + (A - 3)) hsA (by omega)
      rw [show A - (z + (A - 3)) = 3 - z by omega] at h
      refine (top_node header c _ z _ (by omega) h).trans ?_
      simp only [Function.comp]
      rw [Nat.add_comm (A - 3) z]
      exact (full_node header c _ hs _ _ (by omega) (pick_lt hsA (by omega))).symm

end leanSphincs.Fast.Fors8

namespace leanSphincs.Fast

open Spec FastKeccak

theorem forsBatch_eq (header : Packed) (es : Eight Fors.Entry) (states : Eight Packed) :
    forsBatch header es states =
      Eight.zipWith (fun e st ↦ forsEntry header (e, Fors.single 15 st)) es states := by
  apply Eight.ext_get
  intro k hk
  rw [forsBatch, Fors8.openings_get _ _ _ _ hk]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem forsSingle_eq (header : Packed) : forsSingle header = forsEntry header := by
  funext e
  rcases e with ⟨⟨s, c⟩, groups⟩
  unfold forsSingle
  dsimp only
  split
  · rename_i h
    exact Fors8.single_eq header s c groups h.1 h.2
  · rfl

end leanSphincs.Fast
