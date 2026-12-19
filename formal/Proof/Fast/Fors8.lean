module

public import Fast.Signing
public import Proof.Fast.ForsTree
public import HashSigTools.Proof.Leaf8
public import HashSigTools.Proof.Chain20
public import HashSigTools.Proof.Squeeze8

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

theorem leafRow_lane (header : Packed) (c : Nat → Nat) (secrets : Array Nodes8)
    (hs : secrets.size ≤ 2 ^ A) (k : Nat) (hk : k < 8) :
    (leafRow (templates header fun j ↦ c j * 2 ^ A) secrets).map (·.get k) =
      ((secrets.toList.map (·.get k)).zipIdx.map fun (v, i) ↦
        Chain20.chainStep header v (c k * 2 ^ A + i)).toArray := by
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
  have hleaves := leafRow_lane (withHeight header 0) (fun j ↦ (es.get j).2)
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

end leanSphincs.Fast
