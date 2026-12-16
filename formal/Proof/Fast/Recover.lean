module

public import Fast.Recover
public import Proof.Fast.SignChains
public import HashSigTools.Proof.Chains

@[expose] public section

namespace leanSphincs.Fast.Recover

open FastKeccak SignChains

private theorem select_eq (i : Nat) (x : Nat × Node) (v : Node) :
    select i x v = if i ≤ x.1 then x.2 else v := by
  by_cases h : i ≤ x.1 <;> simp [select, mask, h]

/-- Only steps in the intersection of the batch interval and the chain's
remaining suffix contribute to a lane. -/
private def suffix (i n : Nat) (t : Packed) (x : (Nat × Node) × Node) : Node :=
  (List.range' (max i x.1.1) (i + n - max i x.1.1)).foldl (chainStep t) (select i x.1 x.2)

private theorem suffix_zero (i : Nat) (t : Packed) (x : Nat × Node) (v : Node) :
    suffix i 0 t (x, v) = select i x v := by
  simp [suffix, Nat.sub_eq_zero_of_le (Nat.le_max_left i x.1)]

private theorem suffix_succ (i n : Nat) (t : Packed) (x : Nat × Node) (v : Node) :
    suffix (i + 1) n t (x, chainStep t (select i x v) i) = suffix i (n + 1) t (x, v) := by
  simp only [suffix, select_eq]
  by_cases h : i < x.1
  · rw [ite_eq_left (show i + 1 ≤ x.1 from h), ite_eq_left (Nat.le_of_lt h),
      Nat.max_eq_right h, Nat.max_eq_right (Nat.le_of_lt h), show i + 1 + n = i + (n + 1) by omega]
  · rw [ite_eq_right (show ¬i + 1 ≤ x.1 from h), Nat.max_eq_left (show x.1 ≤ i + 1 by omega),
      Nat.max_eq_left (show x.1 ≤ i by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      List.range'_succ, List.foldl_cons]

private theorem loop_eq (ts : Eight Packed) (inputs : Eight (Nat × Node)) (i n : Nat)
    (w : Eight.Wide) :
    loop (Eight.interleave ts) inputs i n w =
      ts.zipWith (suffix i n) (inputs.zipWith Prod.mk (Chain8.digests w)) := by
  induction n generalizing i w with
  | zero => simp only [loop, Eight.zipWith, Four.zipWith, suffix_zero]
  | succ n ih =>
    have step (vs : Eight Node) : Chain8.digests (Chain8.nextState (Eight.interleave ts) vs i) =
        ts.zipWith (fun t v ↦ chainStep t v i) vs := by
      change Chain8.run ts vs i 1 = _
      rw [Chain8.run_eq]
      rfl
    simp only [loop, ih, step, Eight.zipWith, Four.zipWith, suffix_succ]

variable (header : Packed) (start : Nat → Nat) (stop : Nat)

private theorem finish_eq (i : Nat) (x : Item) (v : Node)
    (hs : i ≤ start x.2) (he : i ≤ stop) :
    (suffix i (stop - i) (withHeight header x.2) ((start x.2, x.1), v), x.2) =
      single header start stop x := by
  simp only [suffix, single, Nat.max_eq_right hs, Nat.add_sub_of_le he, select_eq, ite_eq_left hs]

private theorem batch4_eq (xs : Four Item) :
    batch4 header start stop xs = xs.map (single header start stop) := by
  unfold batch4
  dsimp only
  rw [Chain.finish4_eq _ _ _ Chain18.run_eq]
  rfl

private theorem batch8_eq (xs : Eight Item) :
    batch8 header start stop xs = xs.map (single header start stop) := by
  simp only [batch8, loop_eq, Eight.map, Eight.zipWith, Four.map, Four.zipWith, earliest]
  have minimum (a b c : Nat) : min a b ≤ c ↔ a ≤ c ∨ b ≤ c := by omega
  congr 2 <;> apply finish_eq <;> simp [minimum]

private theorem batches_eq (xs : List Item) :
    batches header start stop xs = xs.map (single header start stop) := by
  induction xs using batches.induct header start stop with
  | case1 a b c d e f g h rest ih => rw [batches, batch8_eq, ih]; rfl
  | case2 rest h =>
    rw [batches.eq_2 _ _ _ _ h, mapInFours_eq _ _ (batch4_eq header start stop)]

theorem run_eq (xs : List Node) :
    run header start stop xs = xs.zipIdx.map fun x ↦ (single header start stop x).1 := by
  unfold run
  dsimp only
  rw [batches_eq,
    SignChains.restore (single header start stop) (fun _ ↦ rfl) xs _ ((List.mergeSort_perm _ _).map _),
    List.map_map]
  rfl

end leanSphincs.Fast.Recover
