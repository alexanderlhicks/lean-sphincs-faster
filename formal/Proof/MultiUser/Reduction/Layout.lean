module

public import Proof.MultiUser.Reduction.Nodes
public import Proof.MultiUser.Simulator.Build

@[expose] public section

/-!
# The hash structure of `N` users

The hidden table (`Table N`) holds a seed per user and every part of the answer of every node. A
node's answer (`label`) is glued from its parts (`partsEquiv`), and its input (`build`) is made of
table values:

* the key derivation of user `u`: the SHAKE256 input `T ‖ ADRS(KEYS) ‖ S_u` (`keyTag`);
* a derivation of secrets of user `u`: the SHAKE256 input `P_u ‖ ADRS ‖ S_u`;
* a Keccak-256 node of user `u`: the tweakable input `P_u ‖ ADRS ‖ payload`, the payload made of parts
  of the answers of other nodes of `u` (`Ix.atoms`);
* the randomizer of a message `m` of user `u`: `SK.prf_u ‖ P_u ‖ M'`.

Here `P_u` is the `param` part and `SK.prf_u` the `prf` part of the answer to `u`'s key derivation.
The inputs of different nodes differ as soon as the users have different seeds and two users with
the same parameter differ in `SK.prf` and in every part of `sep` (`Good`, `injective_build`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security leanSphincs.MultiUser.Sim

variable [Params] {N : ℕ}

/-! ## Coordinates and values -/

/-- Every tag. -/
def Tag.all : List Tag := [.lo, .hi, .wide, .narrow, .param, .prf, .tail] ++ List.ofFn Tag.sec

theorem Tag.mem_all (t : Tag) : t ∈ Tag.all := by
  cases t <;> simp [Tag.all]

/-- The key derivation of a user. -/
abbrev keysNode (u : Fin N) : Node N := (u, .inl ())

/-- A node of the key of a user. -/
abbrev ixNode (u : Fin N) (i : Ix) : Node N := (u, .inr (.inl i))

/-- The randomizer of a message of a user. -/
abbrev randNode (u : Fin N) (m : Message) : Node N := (u, .inr (.inr m))

/-- The coordinate of the seed of a user. -/
abbrev seedC (u : Fin N) : Coord N := .inl u

/-- The coordinate of a part of the answer of a node. -/
abbrev partC (b : Node N) (t : Tag) : Coord N := .inr (b, t)

/-- The coordinate of the parameter of a user. -/
abbrev paramC (u : Fin N) : Coord N := partC (keysNode u) .param

/-- The coordinate of the key of the randomizers of a user. -/
abbrev prfC (u : Fin N) : Coord N := partC (keysNode u) .prf

/-- The seed of a user. -/
def seed (T : Table N) (u : Fin N) : MasterSeed := T (seedC u)

/-- The parameter `P` of a user. -/
def param (T : Table N) (u : Fin N) : PublicParameter := T (paramC u)

/-- The key `SK.prf` of the randomizers of a user. -/
def prf (T : Table N) (u : Fin N) : HashOutput := T (prfC u)

/-- A part of the answer of a node, as a hash value (`asDigest`: its first `8 n` bits). -/
def part (T : Table N) (b : Node N) (t : Tag) : Digest := asDigest (T (partC b t))

/-- The parts of the answers of the nodes of a user's key, as hash values. -/
def lab (T : Table N) (u : Fin N) (i : Ix) (t : Tag) : Digest := part T (ixNode u i) t

/-- The answer of a node is its parts. -/
noncomputable def partsEquiv (b : Node N) : (∀ t, BitVec (width b t)) ≃ Rng := kindEquiv b.kind

/-- The answer of a node, glued from its parts. -/
noncomputable def label (T : Table N) (b : Node N) : Rng := partsEquiv b fun t => T (partC b t)

/-- **A table is a seed per user and an answer per node.** -/
noncomputable def tableEquiv : Table N ≃ (Fin N → MasterSeed) × (Node N → Rng) where
  toFun T := (seed T, label T)
  invFun p := fun c => match c with
    | .inl u => p.1 u
    | .inr (b, t) => (partsEquiv b).symm (p.2 b) t
  left_inv T := by
    funext c
    rcases c with u | ⟨b, t⟩
    · rfl
    · exact congrFun ((partsEquiv b).symm_apply_apply fun t => T (partC b t)) t
  right_inv p := by
    refine Prod.ext rfl (funext fun b => ?_)
    exact (partsEquiv b).apply_symm_apply (p.2 b)

/-! ## What the scheme reads of a label -/

/-- The first `n` bytes of the answer to a Keccak-256 node are its `lo` part. -/
theorem truncateHash_label (T : Table N) {b : Node N} (hb : b.kind = .keccak) :
    truncateHash (label T b).1 = part T b .lo :=
  truncateHash_kindEquiv b.kind hb _

/-- The randomizer read from the answer to a Keccak-256 node: its `lo` part, bytes reversed. -/
theorem truncateHashBE_label (T : Table N) {b : Node N} (hb : b.kind = .keccak) :
    truncateHashBE (label T b).1 = Completeness.reverseBytes (part T b .lo) := by
  rw [Completeness.truncateHashBE_eq, truncateHash_label T hb]

/-- The WOTS+C digits of the answer to a Keccak-256 node: those of its `lo` part. -/
theorem outputEncoding_label (T : Table N) {b : Node N} (hb : b.kind = .keccak) :
    TargetSum.outputEncoding (label T b).1 = digitsOfLo (part T b .lo) := by
  rw [outputEncoding_eq_digitsOfLo, truncateHash_label T hb]

/-- Secret `j` of the answer to a derivation of secrets is its `sec j` part. -/
theorem secretOf_label (T : Table N) {b : Node N} (hb : b.kind = .secrets) (j : Fin shakeSlots) :
    secretOf j.val (label T b).2 = part T b (.sec j) :=
  secretOf_kindEquiv b.kind hb _ j

/-- `P` of the answer to a user's key derivation is the user's parameter. -/
theorem keyParameter_label (T : Table N) (u : Fin N) :
    keyParameter (label T (keysNode u)).2 = param T u :=
  (keyParameter_kindEquiv .keys rfl _).trans (asDigest_self _)

/-- `SK.prf` of the answer to a user's key derivation is the user's key of the randomizers. -/
theorem keyPrf_label (T : Table N) (u : Fin N) : keyPrf (label T (keysNode u)).2 = prf T u :=
  keyPrf_kindEquiv _

/-- A part of `n` bytes is its value. -/
theorem part_eq_iff {T T' : Table N} {b : Node N} {t : Tag} (hw : width b t = digestBits) :
    part T b t = part T' b t ↔ T (partC b t) = T' (partC b t) := by
  refine ⟨fun h => asDigest_injective hw.le h, fun h => by rw [part, part, h]⟩

/-! ## The inputs -/

/-- The input of a node, made of the values of the table. -/
def build (T : Table N) : Node N → D
  | (u, .inl _) => .inr (keygenHashInput keyTag .keys (seed T u))
  | (u, .inr (.inl i)) =>
    match i.site with
    | .derive _ dom => .inr (keygenHashInput (param T u) dom (seed T u))
    | .tweak dom => .inl (tweakableHashInput (param T u) dom (payOf i.atoms (lab T u)))
  | (u, .inr (.inr m)) => .inl (randomizerHashInput (prf T u) (param T u) m)

/-- The coordinates that the input of a node is made of: the seed for a derivation, the parameter,
the parts that a payload reads, and the key of the randomizers. -/
def insOf : Node N → List (Coord N)
  | (u, .inl _) => [seedC u]
  | (u, .inr (.inl i)) =>
    match i.site with
    | .derive _ _ => [paramC u, seedC u]
    | .tweak _ => paramC u :: (atomReads i.atoms).map fun jt => partC (ixNode u jt.1) jt.2
  | (u, .inr (.inr _)) => [paramC u, prfC u]

theorem build_keys (T : Table N) (u : Fin N) :
    build T (keysNode u) = .inr (keygenHashInput keyTag .keys (seed T u)) := rfl

theorem build_derive (T : Table N) (u : Fin N) {i : Ix} {read : ShakeRead} {dom : KeygenDomain}
    (h : i.site = .derive read dom) :
    build T (ixNode u i) = .inr (keygenHashInput (param T u) dom (seed T u)) := by
  simp only [build, h]

theorem build_tweak (T : Table N) (u : Fin N) {i : Ix} {dom : HashDomain} (h : i.site = .tweak dom) :
    build T (ixNode u i) = .inl (tweakableHashInput (param T u) dom (payOf i.atoms (lab T u))) := by
  simp only [build, h]

theorem build_rand (T : Table N) (u : Fin N) (m : Message) :
    build T (randNode u m) = .inl (randomizerHashInput (prf T u) (param T u) m) := rfl

theorem insOf_derive (u : Fin N) {i : Ix} {read : ShakeRead} {dom : KeygenDomain}
    (h : i.site = .derive read dom) : insOf (ixNode u i) = [paramC u, seedC u] := by
  simp only [insOf, h]

theorem insOf_tweak (u : Fin N) {i : Ix} {dom : HashDomain} (h : i.site = .tweak dom) :
    insOf (ixNode u i) =
      paramC u :: (atomReads i.atoms).map fun jt => partC (ixNode u jt.1) jt.2 := by
  simp only [insOf, h]

/-- The payload of a node depends only on the parts that it reads. -/
theorem payOf_congr_ins {T T' : Table N} {u : Fin N} {i : Ix} {dom : HashDomain}
    (hs : i.site = .tweak dom) (h : ∀ c ∈ insOf (ixNode u i), T c = T' c) :
    payOf i.atoms (lab T u) = payOf i.atoms (lab T' u) := by
  refine payOf_congr fun j t hj => ?_
  have hc : partC (ixNode u j) t ∈ insOf (ixNode u i) := by
    rw [insOf_tweak u hs]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(j, t), mem_atomReads.mpr hj, rfl⟩)
  simp only [lab, part, h _ hc]

theorem build_congr (T T' : Table N) (b : Node N) (h : ∀ c ∈ insOf b, T c = T' c) :
    build T b = build T' b := by
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · have hs : seed T u = seed T' u := h _ (by simp [insOf])
    simp only [build, hs]
  · rcases hsite : i.site with ⟨read, dom⟩ | dom
    · have hm := insOf_derive u hsite
      have hP : param T u = param T' u := h _ (by rw [hm]; simp)
      have hs : seed T u = seed T' u := h _ (by rw [hm]; simp)
      rw [build_derive T u hsite,
        build_derive T' u hsite, hP, hs]
    · have hm := insOf_tweak u hsite
      have hP : param T u = param T' u := h _ (by rw [hm]; simp)
      rw [build_tweak T u hsite,
        build_tweak T' u hsite, hP, payOf_congr_ins hsite h]
  · have hP : param T u = param T' u := h _ (by simp [insOf])
    have hf : prf T u = prf T' u := h _ (by simp [insOf])
    simp only [build, hP, hf]

theorem build_inj (T T' : Table N) (b : Node N) (h : build T b = build T' b) :
    ∀ c ∈ insOf b, T c = T' c := by
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · intro c hc
    simp only [insOf, List.mem_singleton] at hc
    subst hc
    exact (keygenInput_injective (Sum.inr.inj h)).2.2
  · rcases hsite : i.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u hsite,
        build_derive T' u hsite] at h
      obtain ⟨hP, -, hs⟩ := keygenInput_injective (Sum.inr.inj h)
      intro c hc
      rw [insOf_derive u hsite] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hP
      · exact hs
    · rw [build_tweak T u hsite,
        build_tweak T' u hsite] at h
      obtain ⟨-, hP, hpay⟩ := tweakableInput_injective (Sum.inl.inj h)
      intro c hc
      rw [insOf_tweak u hsite] at hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨jt, hjt, rfl⟩
      · exact hP
      · have hj := mem_atomReads.mp hjt
        exact asDigest_injective (Ix.width_of_mem_atoms hj).le (payOf_inj hpay jt.1 jt.2 hj)
  · obtain ⟨hf, hP, -⟩ := randomizerHashInput_injective (Sum.inl.inj h)
    intro c hc
    simp only [insOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hP
    · exact hf

/-! ## The targets -/

/-- A hash value as a part of some width (its first bits, or itself zero-extended). -/
def ofDigest {w : ℕ} (d : Digest) : BitVec w := BitVec.ofNat w d.toNat

theorem asDigest_eq_iff {w : ℕ} (hw : w = digestBits) (x : BitVec w) (d : Digest) :
    asDigest x = d ↔ x = ofDigest d := by
  subst hw
  rw [asDigest_self]
  unfold ofDigest
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What a fresh answer `y` to an input `x` claims about a node of a user: if `x` is a tweakable input
with an honest payload at an address in range that aims at a part of the node, that the user's
parameter is the input's and that the part is the first `n` bytes of `y.1`. -/
noncomputable def target : Node N → D → Rng → Option (List (Claim (Coord N) Val))
  | (u, .inr (.inl i)), .inl x, y =>
    open scoped Classical in
    if h : ∃ w : PublicParameter × HashDomain × HashInput × Tag,
        w.2.1.InRange ∧ w.2.2.1.length = honestLength w.2.1 ∧
          x = tweakableHashInput w.1 w.2.1 w.2.2.1 ∧ aim w.2.1 = some (i, w.2.2.2) then
      some [⟨paramC u, h.choose.1⟩, ⟨partC (ixNode u i) h.choose.2.2.2, ofDigest (truncateHash y.1)⟩]
    else none
  | _, _, _ => none

/-- The claims of a target: the parameter, and the aimed part. -/
theorem target_eq_some {u : Fin N} {i : Ix} {x : HashInput} {y : Rng}
    {cl : List (Claim (Coord N) Val)} (h : target (ixNode u i) (.inl x) y = some cl) :
    ∃ (P : PublicParameter) (dom : HashDomain) (payload : HashInput) (t : Tag),
      dom.InRange ∧ payload.length = honestLength dom ∧ x = tweakableHashInput P dom payload ∧
        aim dom = some (i, t) ∧
          cl = [⟨paramC u, P⟩, ⟨partC (ixNode u i) t, ofDigest (truncateHash y.1)⟩] := by
  simp only [target, ixNode] at h
  split at h
  · rename_i hex
    obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
    exact ⟨_, _, _, _, h1, h2, h3, h4, (Option.some.inj h).symm⟩
  · simp at h

/-- No node but a node of a key has a target, and only for a Keccak-256 input. -/
theorem target_eq_none {b : Node N} {x : D} {y : Rng} (h : ∀ u i x', b ≠ ixNode u i ∨ x ≠ .inl x') :
    target b x y = none := by
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · rfl
  · rcases x with x | x
    · exact absurd rfl (((h u i x).resolve_left (fun hne => hne rfl)))
    · rfl
  · rfl

/-! ## The hash structure -/

variable (N) in
/-- **The hash structure of `N` users.** -/
noncomputable def builder : Builder (Coord N) (Val (N := N)) (Node N) D Rng where
  ins := fun _ => insOf
  build := build
  ins_congr := fun _ _ _ _ => rfl
  build_congr := build_congr
  build_inj := build_inj
  outs b := Tag.all.map (partC b)
  label := label
  label_congr := fun T T' b h => by
    have hparts : (fun t => T (partC b t)) = fun t => T' (partC b t) :=
      funext fun t => h _ (List.mem_map.mpr ⟨t, Tag.mem_all t, rfl⟩)
    simp only [label, hparts]
  target := target

/-! ## Different nodes hash different inputs -/

/-- The users have different seeds, and two users with the same parameter differ in their keys of
the randomizers and in every part of `sep`. -/
def Good (T : Table N) : Prop :=
  Function.Injective (seed T) ∧ ∀ u v : Fin N, u ≠ v → param T u = param T v →
    prf T u ≠ prf T v ∧ ∀ c ∈ sep, lab T u c.1 c.2 ≠ lab T v c.1 c.2

instance (T : Table N) : Decidable (Good T) :=
  inferInstanceAs (Decidable (Function.Injective (seed T) ∧ ∀ u v : Fin N, u ≠ v →
    param T u = param T v → prf T u ≠ prf T v ∧ ∀ c ∈ sep, lab T u c.1 c.2 ≠ lab T v c.1 c.2))

/-- The payload of an encoding determines its counter. -/
theorem counter_eq_of_payOf {key : KeyAt} {c c' : Counter} {lab lab' : Ix → Tag → Digest}
    (h : payOf (Ix.atoms (.inl (.enc key c))) lab = payOf (Ix.atoms (.inl (.enc key c'))) lab') :
    c = c' := by
  simp only [Ix.atoms, payOf_cons, payOf_nil, Atom.eval, List.append_nil] at h
  have hlen : ((messageAtom key).eval lab).length = ((messageAtom key).eval lab').length := by
    rw [Atom.length_eval, Atom.length_eval]
  exact bytesBE_injective (List.append_inj h hlen).2

/-- **Different nodes hash different inputs** when the users have different seeds and two users
with the same parameter differ in their keys of the randomizers and in the parts of `sep`. -/
theorem injective_build {T : Table N} (hT : Good T) : Function.Injective (build T) := by
  have hlen : ∀ (u : Fin N) {i : Ix} {dom : HashDomain}, i.site = .tweak dom →
      (payOf i.atoms (lab T u)).length = honestLength dom := fun u i dom hs => by
    rw [length_payOf, Ix.atomsLength_eq hs]
  rintro ⟨u, ⟨⟩ | i | m⟩ ⟨u', ⟨⟩ | i' | m'⟩ h
  · rw [hT.1 (keygenInput_injective (Sum.inr.inj h)).2.2]
  · exfalso
    rcases hs : i'.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u' hs] at h
      exact Ix.derive_ne_keys hs (keygenInput_injective (Sum.inr.inj h)).2.1.symm
    · rw [build_tweak T u' hs] at h
      exact absurd h (by simp [build])
  · exact absurd h (by simp [build])
  · exfalso
    rcases hs : i.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u hs] at h
      exact Ix.derive_ne_keys hs (keygenInput_injective (Sum.inr.inj h)).2.1
    · rw [build_tweak T u hs] at h
      exact absurd h (by simp [build])
  · rcases hs : i.site with ⟨read, dom⟩ | dom <;> rcases hs' : i'.site with ⟨read', dom'⟩ | dom'
    · rw [build_derive T u hs, build_derive T u' hs'] at h
      obtain ⟨-, rfl, hseed⟩ := keygenInput_injective (Sum.inr.inj h)
      rw [hT.1 hseed, Ix.eq_of_derive hs hs']
    · rw [build_derive T u hs, build_tweak T u' hs'] at h
      exact absurd h (by simp)
    · rw [build_tweak T u hs, build_derive T u' hs'] at h
      exact absurd h (by simp)
    · rw [build_tweak T u hs, build_tweak T u' hs'] at h
      obtain ⟨hf, hP, hpay⟩ := tweakableInput_injective (Sum.inl.inj h)
      obtain rfl : i = i' := by
        rcases Ix.eq_of_fields hs hs' hf with rfl | ⟨key, c, c', rfl, rfl⟩
        · rfl
        · rw [counter_eq_of_payOf hpay]
      by_cases hu : u = u'
      · rw [hu]
      · exfalso
        obtain ⟨j, t, hj, hsep⟩ := Ix.exists_sep i (Ix.kind_of_tweak hs)
        exact (hT.2 u u' hu hP).2 (j, t) hsep (payOf_inj hpay j t hj)
  · exfalso
    rcases hs : i.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u hs] at h
      exact absurd h (by simp [build])
    · rw [build_tweak T u hs] at h
      exact randomizer_ne_tweakable_honest _ _ _ _ _ _ (hlen u hs) (Sum.inl.inj h).symm
  · exact absurd h (by simp [build])
  · exfalso
    rcases hs : i'.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u' hs] at h
      exact absurd h (by simp [build])
    · rw [build_tweak T u' hs] at h
      exact randomizer_ne_tweakable_honest _ _ _ _ _ _ (hlen u' hs) (Sum.inl.inj h)
  · obtain ⟨hf, hP, rfl⟩ := randomizerHashInput_injective (Sum.inl.inj h)
    by_cases hu : u = u'
    · rw [hu]
    · exact absurd hf (hT.2 u u' hu hP).1

/-- A digest input is the input of no node. -/
theorem build_ne_digestInput (T : Table N) (b : Node N) (P : PublicParameter) (root : Digest)
    (m : Message) (R : Randomness) : build T b ≠ .inl (messageDigestInput P root m R) := by
  obtain ⟨u, ⟨⟩ | i | m'⟩ := b
  · simp [build]
  · rcases hs : i.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u hs]
      simp
    · rw [build_tweak T u hs]
      intro h
      refine digest_ne_tweakable_honest _ _ _ _ _ _ _ ?_ (Sum.inl.inj h).symm
      rw [length_payOf, Ix.atomsLength_eq hs]
  · intro h
    exact randomizer_ne_digest _ _ _ _ _ _ _ (Sum.inl.inj h)

/-- A node's input is a Keccak-256 input exactly when the node is a Keccak-256 node. -/
theorem build_isLeft (T : Table N) (b : Node N) : (build T b).isLeft = true ↔ b.kind = .keccak := by
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · simp [build, Node.kind]
  · rcases hs : i.site with ⟨read, dom⟩ | dom
    · rw [build_derive T u hs]
      simp [Node.kind, Ix.kind_of_derive hs]
    · rw [build_tweak T u hs]
      simp [Node.kind, Ix.kind_of_tweak hs]
  · simp [build, Node.kind]

/-! ## Ranks -/

/-- The rank of a node: the key derivation first, a payload made of parts of nodes of smaller
rank. -/
def nodeRank : Node N → ℕ
  | (_, .inl _) => 0
  | (_, .inr (.inl i)) => i.rank + 1
  | (_, .inr (.inr _)) => 1

/-- **An input is made of parts of the answers of nodes of smaller rank.** -/
theorem nodeRank_ins {b b' : Node N} {t : Tag} (h : partC b' t ∈ insOf b) :
    nodeRank b' < nodeRank b := by
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · simp [insOf, partC, seedC] at h
  · rcases hs : i.site with ⟨read, dom⟩ | dom
    · rw [insOf_derive u hs] at h
      simp only [paramC, partC, seedC, keysNode, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, List.not_mem_nil, or_false] at h
      obtain ⟨rfl, -⟩ := h
      simp [nodeRank]
    · rw [insOf_tweak u hs] at h
      simp only [paramC, partC, keysNode, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq,
        List.mem_map] at h
      rcases h with ⟨rfl, -⟩ | ⟨jt, hjt, hjt'⟩
      · simp [nodeRank]
      · obtain ⟨rfl, rfl⟩ := hjt'
        have := Ix.rank_atoms (mem_atomReads.mp hjt)
        simp only [nodeRank]
        omega
  · simp only [insOf, paramC, prfC, partC, keysNode, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [nodeRank]

end leanSphincs.MultiUser.Core

end
