module

public import Fast.Fors
public import Proof.Fast.Tree
public import HashSigTools.Proof.Leaf8
public import HashSigTools.Proof.ShakeChains

@[expose] public section

namespace leanSphincs.Fast.Fors

open Spec FastKeccak FastKeccak.Leaf8

theorem mapDerived_eq {α : Type} (batch : Eight Entry → Eight Packed → Eight α)
    (f : Material → α)
    (hb : ∀ es states, batch es states = Eight.zipWith (fun e st ↦ f (e, single 15 st)) es states)
    (input : Nat → Bytes) (entries : List Entry) :
    mapDerived batch f input entries = entries.map fun x ↦ f (x, single 15 (initial (input x.2))) := by
  induction entries using mapDerived.induct batch input with
  | case1 a b c d e g h i rest ih => rw [mapDerived, hb, ih]; rfl
  | case2 rest h => rw [mapDerived.eq_2 _ _ _ _ h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Each iteration consumes 170 consecutive rate lanes. Check all 17
groups against the continuous lane reader, with an arbitrary suffix. -/
private theorem single_eq (n start : Nat) (s : Packed) :
    nodes (single n s) = ShakeChains.consume (fun _ ↦ id) start (n * 17 + 1)
      (ShakeChains.squeezeLanes (n * 10) s) := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    rw [single, Nat.succ_mul, Nat.succ_mul]
    have h := ih (start + 68) (next (blocks 10 s))
    simp only [blocks] at h ⊢
    unfold prepend17
    simp only [nodes, h]
    rfl

theorem single_initial (input : Bytes) :
    nodes (single 15 (initial input)) = ShakeChains.starts input (2 ^ A / 4) := by
  rw [single_eq 15 0]
  rfl

theorem secret_eq (xs : List (Four Node)) (s : Nat) :
    secret xs s = ((nodes xs).map writeNode).getD s [] := by
  induction xs generalizing s with
  | nil => simp [secret, nodes]
  | cons x xs ih =>
    match s with
    | 0 | 1 | 2 | 3 => rfl
    | j + 4 => exact ih j

theorem leaves_eq (header : Packed) (base start : Nat) (xs : List (Four Node)) :
    leaves header base start xs =
      ((nodes xs).zipIdx start).map fun (v, i) ↦ chainStep header v (base + i) := by
  induction start, xs using leaves.induct header base with
  | case1 start a b rest ih =>
    rw [leaves, hashEight_eq, ih]
    rfl
  | case2 start a => rw [leaves, permute4_eq]; rfl
  | case3 => rfl

end leanSphincs.Fast.Fors
