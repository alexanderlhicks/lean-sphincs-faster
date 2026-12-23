module

public import Proof.MultiUser.Reduction.Parts
public import Proof.Scheme.Domains

@[expose] public section

/-!
# Payloads made of parts

Every payload of a tweakable hash of the scheme is a concatenation of atoms: hash values of `n`
bytes, each a part of the answer of a node (`Atom.part`, serialized least significant byte first as
the scheme does with `bytesLE`), and bytes that do not depend on the key (`Atom.const`). The seed
never enters a payload: it enters SHAKE256 inputs only. A payload given by its atoms determines the
parts that it contains (`payOf_inj`) and depends on nothing else (`payOf_congr`).
-/

namespace leanSphincs.MultiUser.Core

variable [Params]

/-- A part of a payload. -/
inductive Atom (Idx : Type) where
  /-- A part of the answer of a node, as a hash value of `n` bytes. -/
  | part (i : Idx) (t : Tag)
  /-- Bytes that do not depend on the key. -/
  | const (value : HashInput)
deriving DecidableEq

namespace Atom

variable {Idx : Type}

/-- The bytes of an atom, given the parts of the answers as hash values. -/
def eval (lab : Idx → Tag → Digest) : Atom Idx → HashInput
  | .part i t => bytesLE hashBytes (lab i t)
  | .const value => value

/-- The length of an atom. -/
def length : Atom Idx → ℕ
  | .part _ _ => hashBytes
  | .const value => value.length

theorem length_eval (lab : Idx → Tag → Digest) (atom : Atom Idx) :
    (atom.eval lab).length = atom.length := by
  cases atom with
  | part i t => exact bytesLE_length hashBytes (lab i t)
  | const value => rfl

/-- An atom over more nodes. -/
def map {Idx' : Type} (f : Idx → Idx') : Atom Idx → Atom Idx'
  | .part i t => .part (f i) t
  | .const value => .const value

@[simp] theorem length_map {Idx' : Type} (f : Idx → Idx') (atom : Atom Idx) :
    (atom.map f).length = atom.length := by
  cases atom <;> rfl

theorem eval_map {Idx' : Type} (f : Idx → Idx') (lab : Idx' → Tag → Digest) (atom : Atom Idx) :
    (atom.map f).eval lab = atom.eval (fun i t => lab (f i) t) := by
  cases atom <;> rfl

end Atom

variable {Idx : Type}

/-- The payload with these atoms. -/
def payOf (atoms : List (Atom Idx)) (lab : Idx → Tag → Digest) : HashInput :=
  (atoms.map (Atom.eval lab)).flatten

/-- The length of a payload with these atoms. -/
def atomsLength (atoms : List (Atom Idx)) : ℕ := (atoms.map Atom.length).sum

@[simp] theorem payOf_nil (lab : Idx → Tag → Digest) : payOf ([] : List (Atom Idx)) lab = [] := rfl

@[simp] theorem payOf_cons (atom : Atom Idx) (atoms : List (Atom Idx)) (lab : Idx → Tag → Digest) :
    payOf (atom :: atoms) lab = atom.eval lab ++ payOf atoms lab := rfl

theorem payOf_append (atoms atoms' : List (Atom Idx)) (lab : Idx → Tag → Digest) :
    payOf (atoms ++ atoms') lab = payOf atoms lab ++ payOf atoms' lab := by
  simp [payOf]

theorem length_payOf (atoms : List (Atom Idx)) (lab : Idx → Tag → Digest) :
    (payOf atoms lab).length = atomsLength atoms := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    rw [payOf_cons, List.length_append, ih, Atom.length_eval]
    simp [atomsLength]

@[simp] theorem atomsLength_nil : atomsLength ([] : List (Atom Idx)) = 0 := rfl

@[simp] theorem atomsLength_cons (atom : Atom Idx) (atoms : List (Atom Idx)) :
    atomsLength (atom :: atoms) = atom.length + atomsLength atoms := by
  simp [atomsLength]

@[simp] theorem atomsLength_append (atoms atoms' : List (Atom Idx)) :
    atomsLength (atoms ++ atoms') = atomsLength atoms + atomsLength atoms' := by
  simp [atomsLength]

/-- Atoms of one length. -/
theorem atomsLength_eq_mul {atoms : List (Atom Idx)} {n : ℕ}
    (h : ∀ atom ∈ atoms, atom.length = n) : atomsLength atoms = n * atoms.length := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    rw [atomsLength_cons, h atom List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem atom ha), List.length_cons, Nat.mul_succ,
      Nat.add_comm]

@[simp] theorem atomsLength_map {Idx' : Type} (f : Idx → Idx') (atoms : List (Atom Idx)) :
    atomsLength (atoms.map (Atom.map f)) = atomsLength atoms := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih => rw [List.map_cons, atomsLength_cons, atomsLength_cons, ih, Atom.length_map]

theorem payOf_map {Idx' : Type} (f : Idx → Idx') (lab : Idx' → Tag → Digest)
    (atoms : List (Atom Idx)) :
    payOf (atoms.map (Atom.map f)) lab = payOf atoms (fun i t => lab (f i) t) := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih => rw [List.map_cons, payOf_cons, payOf_cons, ih, Atom.eval_map]

/-- A payload depends on the parts that it contains only. -/
theorem payOf_congr {atoms : List (Atom Idx)} {lab lab' : Idx → Tag → Digest}
    (h : ∀ i t, Atom.part i t ∈ atoms → lab i t = lab' i t) : payOf atoms lab = payOf atoms lab' := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    rw [payOf_cons, payOf_cons, ih fun i t hmem => h i t (List.mem_cons_of_mem atom hmem)]
    cases atom with
    | part i t => simp only [Atom.eval, h i t List.mem_cons_self]
    | const value => rfl

/-- A payload determines the parts that it contains. -/
theorem payOf_inj {atoms : List (Atom Idx)} {lab lab' : Idx → Tag → Digest}
    (h : payOf atoms lab = payOf atoms lab') : ∀ i t, Atom.part i t ∈ atoms → lab i t = lab' i t := by
  induction atoms with
  | nil => intro i t hmem; exact absurd hmem (by simp)
  | cons atom atoms ih =>
    rw [payOf_cons, payOf_cons] at h
    obtain ⟨hatom, hrest⟩ := List.append_inj h (by rw [Atom.length_eval, Atom.length_eval])
    intro i t hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact bytesLE_injective hatom
    · exact ih hrest i t hmem

/-- Two payloads with the same atoms but the last ones, of one length, are equal only if their
last atoms are. -/
theorem payOf_append_inj {atoms atoms' : List (Atom Idx)} {lab lab' : Idx → Tag → Digest}
    (h : payOf (atoms ++ atoms') lab = payOf (atoms ++ atoms') lab') :
    payOf atoms' lab = payOf atoms' lab' := by
  rw [payOf_append, payOf_append] at h
  exact (List.append_inj h (by rw [length_payOf, length_payOf])).2

/-- The parts among the atoms. -/
def atomReads (atoms : List (Atom Idx)) : List (Idx × Tag) :=
  atoms.filterMap fun atom =>
    match atom with
    | .part i t => some (i, t)
    | .const _ => none

theorem mem_atomReads {atoms : List (Atom Idx)} {it : Idx × Tag} :
    it ∈ atomReads atoms ↔ Atom.part it.1 it.2 ∈ atoms := by
  unfold atomReads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨atom, hmem, hatom⟩
    cases atom with
    | part i t =>
      simp only [Option.some.injEq] at hatom
      subst hatom
      exact hmem
    | const value => simp at hatom
  · intro hmem
    exact ⟨_, hmem, rfl⟩

end leanSphincs.MultiUser.Core

end
