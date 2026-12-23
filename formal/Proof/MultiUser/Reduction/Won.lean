module

public import Proof.MultiUser.Reduction.Breaks
public import Proof.MultiUser.Soundness.Scheme
public import Proof.MultiUser.Reduction.Uniform

@[expose] public section

/-!
# A won game ends in the event

The game with the keys of a table, under the simulator with the table: if it is won, a guess at a
hidden value was right or the game ends in `Event` (`tableWon_event`). So the game of `N` keys is
won at most as often as a uniform table is not good or has an encoding of a user that is the first
valid encoding of the same key of another user with the same parameter (`NoEncClash`), or the game
with revealed keys under the lazy table ends in `Event` or pays for its guesses
(`average_seededGame_le_event`). Both carry the hypothesis `0 < keptHeight topLayer`, which
`forgery_breaks_or_covered` needs.

Two users may have the same parameter. A Keccak-256 input with a user's parameter that the
simulator answered is then the input of a node of a user with this parameter, or of no node
(`node_or_fresh`); the input of a randomizer node is never answered, since its key `SK.prf` is
never public. In a good table, two users with the same parameter have different labels at every
part of `sep`.

At the end of a game, take the function that answers the nodes by their labels and every other
input as the log of the simulator (`endFun`). Under it the answers of the game are the signatures
of the scheme and the forgery verifies, so its verification breaks a hash of the key of its user or
its digest is covered (`forgery_breaks_or_covered`). Each way of breaking a hash shows in the
state of the simulator:

* a Keccak-256 input at the address of an honest hash of the key with the honest answer's first
  `n` bytes, or at an address off the spine with the first `n` bytes of the surrogate of its level:
  a guess was right (the input is the input of a node with a part that is not public), or the flag
  is set (the input is no node's, and its answer met a target);
* a hidden chain step or FORS secret: the simulator answered a node with a part that is not public;
* a collision with a signed encoding: `EncColl`, or a guess was right.

If the digest is covered, the game's `Covered` holds: the per-target limit enters through
`¬ Exhausted r`, which says that the user of the forgery was asked for at most `r` distinct
messages.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.Security leanSphincs.MultiUser leanSphincs.MultiUser.Sim
  leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ} {T : Table N}

/-! ## Answered inputs -/

/-- **An answered input under the parameter of a user**, at an address in range: unless a guess at
a hidden value was right, it is the input of a node of a user with this parameter, at this
address, with this payload, or it is the input of no node. -/
theorem node_or_fresh {O : List (Fin N × Index × Sel)} {s : State D Rng}
    {hs : HState (Coord N) (Val (N := N)) D Rng}
    (hsound : Sound (builder N).graph T (PubT T O) s hs) (u : Fin N) {dom : HashDomain}
    (hrange : dom.InRange) {payload : HashInput} {y : Rng}
    (hlog : s.log (.inl (tweakableHashInput (param T u) dom payload)) = some y) :
    hs.hit = true ∨
      (∃ (u' : Fin N) (i : Ix), param T u' = param T u ∧ i.site = .tweak dom ∧
        payOf i.atoms (lab T u') = payload ∧
        build T (ixNode u' i) = .inl (tweakableHashInput (param T u) dom payload)) ∨
      ∀ b, build T b ≠ .inl (tweakableHashInput (param T u) dom payload) := by
  by_cases hb : ∃ b, build T b = .inl (tweakableHashInput (param T u) dom payload)
  · obtain ⟨⟨u', ⟨⟩ | i | m⟩, hb⟩ := hb
    · exact absurd hb (by simp [build])
    · rcases hsite : i.site with ⟨read, d⟩ | d
      · rw [build_derive T u' hsite] at hb
        exact absurd hb (by simp)
      · have hb' := hb
        rw [build_tweak T u' hsite] at hb'
        obtain ⟨hf, hP, hpay⟩ := tweakableInput_injective (Sum.inl.inj hb')
        obtain rfl := Security.hashFields_injective (Ix.inRange hsite) hrange hf
        exact Or.inr (Or.inl ⟨u', i, hP, hsite, hpay, hb⟩)
    · rw [← hb] at hlog
      rcases Builder.public_of_sound (builder N) hsound (b := randNode u' m) hlog with hhit | hpub
      · exact Or.inl hhit
      · have hprf : Tag.prf = Tag.param := hpub (prfC u') (by
          change prfC u' ∈ [paramC u', prfC u']
          simp)
        exact absurd hprf (by simp)
  · exact Or.inr (Or.inr fun b hb' => hb ⟨b, hb'⟩)

/-- **The answer to an input of no node meets the target that its address aims at**: if the first
`n` bytes of the answer are the aimed part of a node of the user whose parameter the input has, the
flag is set. -/
theorem flag_of_aimed {s : State D Rng} (hflag : Flagged (builder N).graph T s) (u : Fin N)
    {dom : HashDomain} (hrange : dom.InRange) {payload : HashInput}
    (hlen : payload.length = honestLength dom) {y : Rng}
    (hlog : s.log (.inl (tweakableHashInput (param T u) dom payload)) = some y)
    (hno : ∀ b, build T b ≠ .inl (tweakableHashInput (param T u) dom payload))
    {i : Ix} {t : Tag} (haim : aim dom = some (i, t)) (hy : truncateHash y.1 = lab T u i t) :
    s.flag = true := by
  have hex : ∃ w : PublicParameter × HashDomain × HashInput × Tag,
      w.2.1.InRange ∧ w.2.2.1.length = honestLength w.2.1 ∧
        tweakableHashInput (param T u) dom payload = tweakableHashInput w.1 w.2.1 w.2.2.1 ∧
          aim w.2.1 = some (i, w.2.2.2) :=
    ⟨(param T u, dom, payload, t), hrange, hlen, rfl, haim⟩
  rcases hcl : target (ixNode u i) (.inl (tweakableHashInput (param T u) dom payload)) y with
    _ | cl
  · exfalso
    simp only [target, ixNode] at hcl
    split at hcl
    · exact absurd hcl (by simp)
    · rename_i hnot
      exact hnot hex
  · obtain ⟨P', dom', payload', t', hrange', -, heq, haim', rfl⟩ := target_eq_some hcl
    obtain ⟨hf, hP, -⟩ := tweakableInput_injective heq
    obtain rfl := Security.hashFields_injective hrange hrange' hf
    rw [haim] at haim'
    obtain rfl : t = t' := (Prod.mk.inj (Option.some.inj haim')).2
    refine Builder.flag_of_flagged (builder N) hflag hlog hno (b := ixNode u i) hcl ?_
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hP
    · exact (asDigest_eq_iff (width_of_aim haim) _ _).mp hy.symm

/-! ## The function at the end of a game -/

/-- The function at the end of a game: the input of every node is answered by its label, every
other input as the log answered it (`default` where it has no answer). -/
noncomputable def endFun (T : Table N) (s : State D Rng) : HashFun :=
  fun x => @dite _ (∃ b, build T b = x) (Classical.propDecidable _)
    (fun h => label T h.choose) fun _ => logFun s.log x

/-- The function at the end of a game follows the table and extends the log. -/
theorem compatible_endFun (hT : Good T) {s : State D Rng}
    {hs : HState (Coord N) (Val (N := N)) D Rng} (hc : Consistent (builder N).graph T s hs) :
    Compatible T s (endFun T s) := by
  refine ⟨fun b => ?_, fun x y hxy => ?_⟩
  · have h : ∃ b', build T b' = build T b := ⟨b, rfl⟩
    unfold endFun
    rw [dite_eq_left h, injective_build hT h.choose_spec]
  · unfold endFun
    by_cases h : ∃ b, build T b = x
    · rw [dite_eq_left h]
      exact ((hc x y hxy).1 h.choose h.choose_spec).symm
    · rw [dite_eq_right h]
      exact logFun_of_some hxy

/-! ## The signatures of a user -/

/-- The messages of the signing requests of user `u` that the game answered with a signature, with
the signature. -/
def sigsOf (g : GameState N) (u : Fin N) : List (Message × Signature) :=
  g.signed.filterMap fun entry =>
    if entry.1.1 = u then entry.2.map fun sig => (entry.1.2, sig) else none

theorem mem_sigsOf {g : GameState N} {u : Fin N} {e : Message × Signature} :
    e ∈ sigsOf g u ↔ ∃ entry ∈ g.signed, entry.1 = (u, e.1) ∧ entry.2 = some e.2 := by
  unfold sigsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨entry, hentry, h⟩
    by_cases hu : entry.1.1 = u
    · rw [ite_eq_left hu] at h
      obtain ⟨sig, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨entry, hentry, Prod.ext hu rfl, hs⟩
    · rw [ite_eq_right hu] at h
      exact absurd h (by simp)
  · rintro ⟨entry, hentry, h1, h2⟩
    refine ⟨entry, hentry, ?_⟩
    rw [h1, h2]
    simp

variable {g : GameState N} {z : SimState N} {H : HashFun}

/-- The signatures that the game gave a user are the signer's. -/
theorem EInv.signed_sigs (h : EInv T (g, z)) (hH : Compatible T z.1 H) (u : Fin N) :
    Signed H (seed T u) (sigsOf g u) := by
  intro e he
  obtain ⟨entry, hentry, h1, h2⟩ := mem_sigsOf.mp he
  have hs := h.signed H hH entry hentry
  rw [h1, h2] at hs
  rw [secretKeyOf_table (hH.keyLabelled u)]
  exact hs.symm

/-- Every opened index and selection of a user is that of the digest of a signature that the game
gave the user. -/
theorem EInv.sigs_of_opened (h : EInv T (g, z)) (hH : Compatible T z.1 H) (u : Fin N)
    (index : Index) (sel : Sel) (ho : openedOf g.opened u index sel) :
    ∃ e ∈ sigsOf g u, signedDigest H (tablePublicKey T u) e = (index, sel) := by
  obtain ⟨entry, hentry, h1, sig, hsig, hidx, hsel⟩ := h.signed_of_opened H hH (u, index, sel) ho
  refine ⟨(entry.1.2, sig), mem_sigsOf.mpr ⟨entry, hentry, Prod.ext h1 rfl, hsig⟩, ?_⟩
  exact Prod.ext hidx hsel

/-- The index and the selection of the digest of every signature that the game gave a user are
opened. -/
theorem EInv.opened_of_sigs (h : EInv T (g, z)) (hH : Compatible T z.1 H) {u : Fin N}
    {e : Message × Signature} (he : e ∈ sigsOf g u) :
    (u, signedDigest H (tablePublicKey T u) e) ∈ g.opened := by
  obtain ⟨entry, hentry, h1, h2⟩ := mem_sigsOf.mp he
  have ho := h.opened_of_signed H hH entry hentry e.2 h2
  rw [h1] at ho
  exact ho

/-! ## The ways to break a hash -/

/-- **A collision with an honest hash of the key**: a guess at a hidden value was right, or the
flag is set. -/
theorem flag_of_hashed (hT : Good T) (h : EInv T (g, z)) (hH : Compatible T z.1 H) (u : Fin N)
    {dom : HashDomain} {honest payload : HashInput}
    (hhonest : HonestInput H (param T u) (seed T u) dom honest)
    (hlength : payload.length = honest.length) (hne : payload ≠ honest)
    (hlog : z.1.log (.inl (tweakableHashInput (param T u) dom payload)) =
      some (H (.inl (tweakableHashInput (param T u) dom payload))))
    (hout : truncateHash (H (.inl (tweakableHashInput (param T u) dom payload))).1 =
      truncateHash (H (.inl (tweakableHashInput (param T u) dom honest))).1) :
    z.2.hit = true ∨ z.1.flag = true := by
  have hKL := hH.keyLabelled u
  obtain ⟨i, hsite, hpay, haim⟩ := honest_node hKL hhonest
  have hrange := Ix.inRange hsite
  have hy : truncateHash (H (.inl (tweakableHashInput (param T u) dom payload))).1 = lab T u i .lo := by
    rw [hout, input_of_node hsite hpay, hH.1]
    exact truncateHash_label T (b := ixNode u i) (Ix.kind_of_tweak hsite)
  have hlen : payload.length = honestLength dom := by
    rw [hlength, ← hpay, length_payOf, Ix.atomsLength_eq hsite]
  rcases node_or_fresh h.inv.sound u hrange hlog with
    hhit | ⟨u', i', hP', hsite', hpay', hbuild⟩ | hno
  · exact Or.inl hhit
  · exfalso
    obtain rfl : i' = i := by
      rcases Ix.eq_of_tweak hsite' hsite with rfl | ⟨key, c, c', rfl, rfl⟩
      · rfl
      · obtain rfl := Site.tweak.inj hsite
        rw [aim_encoding] at haim
        exact absurd haim (by simp)
    by_cases hu : u' = u
    · subst hu
      exact hne (hpay'.symm.trans hpay)
    · have h1 : truncateHash (H (.inl (tweakableHashInput (param T u) dom payload))).1 =
          lab T u' i' .lo := by
        rw [← hbuild, hH.1]
        exact truncateHash_label T (b := ixNode u' i') (Ix.kind_of_tweak hsite')
      exact (hT.2 u' u hu hP').2 (i', .lo) (mem_sep.mpr (sepPart_of_aim haim)) (h1.symm.trans hy)
  · exact Or.inr (flag_of_aimed h.inv.flagged u hrange hlen hlog hno haim hy)

/-- **A hit of a surrogate**: a guess at a hidden value was right, or the flag is set. -/
theorem flag_of_surrogate (h : EInv T (g, z)) (hH : Compatible T z.1 H) (u : Fin N)
    (hb : 0 < keptHeight topLayer) {level : ℕ} (hlow : keptHeight topLayer ≤ level)
    (hhigh : level < layerHeight topLayer) {payload : HashInput}
    (hlength : payload.length = 2 * hashBytes)
    (hlog : z.1.log (.inl (tweakableHashInput (param T u) (.node topLayer rootTree level 1)
      payload)) = some (H (.inl (tweakableHashInput (param T u) (.node topLayer rootTree level 1)
        payload))))
    (hout : truncateHash (H (.inl (tweakableHashInput (param T u) (.node topLayer rootTree level 1)
        payload))).1 = surrogateH H (param T u) (seed T u) level) :
    z.2.hit = true ∨ z.1.flag = true := by
  have hKL := hH.keyLabelled u
  have hoff : OffSpine level 1 := ⟨by omega, hlow, hhigh, one_ne_zero⟩
  have hrange : (HashDomain.node topLayer rootTree level 1).InRange := by
    have := layerHeight_le_32 topLayer
    exact ⟨by omega, by decide⟩
  rcases node_or_fresh h.inv.sound u hrange hlog with
    hhit | ⟨u', i', -, hsite', -, hbuild⟩ | hno
  · exact Or.inl hhit
  · obtain ⟨atom, hatom, hpub⟩ := offSpine_not_pub (lab := lab T u')
      (Ou := openedOf g.opened u') hoff hsite'
    rw [← hbuild] at hlog
    exact Or.inl (hit_of_logged h.inv.sound hlog hatom hpub)
  · refine Or.inr (flag_of_aimed h.inv.flagged u hrange hlength hlog hno (aim_offSpine hoff) ?_)
    rw [hout, surrogateH_table hKL hlow hhigh, secAtom_eq (offSpine_lt_shakeSlots hoff)]
    rfl

/-- **A hidden chain step**: a guess at a hidden value was right. -/
theorem hit_of_hiddenChain (h : EInv T (g, z)) (hH : Compatible T z.1 H) (u : Fin N)
    {index : Index} {lay : Layer} {c : ChainIndex} {step : ChainStep}
    (hhidden : ChainHidden H (seed T u) (sigsOf g u) index lay c step) {y : Rng}
    (hlog : z.1.log (.inl (tweakableHashInput (param T u)
      (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) c step)
      (bytesLE hashBytes (chainValueH H (param T u) (seed T u) lay (treeIndexAt index lay)
        (leafIndexAt index lay) c step.val)))) = some y) :
    z.2.hit = true := by
  have hKL := hH.keyLabelled u
  have hlog' : z.1.log (build T (ixNode u (.inl (.step (keyOn index lay) c step)))) = some y :=
    (congrArg z.1.log (input_of_node (i := .inl (.step (keyOn index lay) c step)) rfl
      (step_payload hKL index lay c step))).symm.trans hlog
  exact hit_of_logged h.inv.sound hlog' (atom := chainAtom (keyOn index lay) c step.val)
    (by simp [Ix.atoms])
    (hiddenChain_not_pub hKL (h.signed_sigs hH u) (h.sigs_of_opened hH u) hhidden)

/-- **A hidden FORS secret**: a guess at a hidden value was right. -/
theorem hit_of_hiddenSecret (h : EInv T (g, z)) (hH : Compatible T z.1 H) (u : Fin N)
    {index : Index} {κ : FTree} {leaf : FLeaf}
    (hunopened : ¬∃ s ∈ openedAt H (publicKeyOf H (seed T u)) (sigsOf g u) index, s κ = leaf)
    {y : Rng}
    (hlog : z.1.log (.inl (tweakableHashInput (param T u) (.forsLeaf index κ leaf)
      (bytesLE hashBytes (forsSecretH H (param T u) (seed T u) index κ leaf)))) = some y) :
    z.2.hit = true := by
  have hKL := hH.keyLabelled u
  have hlog' : z.1.log (build T (ixNode u (.inr (.fleaf index κ leaf)))) = some y :=
    (congrArg z.1.log (input_of_node (i := .inr (.fleaf index κ leaf)) rfl
      (fleaf_payload hKL index κ leaf))).symm.trans hlog
  exact hit_of_logged h.inv.sound hlog' (atom := secAtom (.inr (.fsec index κ)) leaf.val)
    (by simp [Ix.atoms]) (hiddenSecret_not_pub hKL (h.sigs_of_opened hH u) hunopened)

/-- **A collision with a signed encoding**: a guess at a hidden value was right, or the first valid
encoding of a key of a user has a collision (`EncColl`). -/
theorem encColl_of_collision (hE : NoEncClash T) (h : EInv T (g, z)) (hH : Compatible T z.1 H)
    (u : Fin N) {e : Message × Signature} (he : e ∈ sigsOf g u) (lay : Layer)
    {message : HashInput} {counter : Counter} (hlength : message.length = hashBytes)
    (hne : message ++ bytesBE 4 counter ≠
      keyMessageH H (param T u) (seed T u) lay
          (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
          (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay) ++
        bytesBE 4 (e.2.layers lay).counter)
    (hlog : z.1.log (.inl (tweakableHashInput (param T u)
      (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
        (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
      (message ++ bytesBE 4 counter))) = some (H (.inl (tweakableHashInput (param T u)
      (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
        (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
      (message ++ bytesBE 4 counter)))))
    (hout : truncateHash (H (.inl (tweakableHashInput (param T u)
        (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
          (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
        (message ++ bytesBE 4 counter)))).1 =
      truncateHash (H (.inl (tweakableHashInput (param T u)
        (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
          (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
        (keyMessageH H (param T u) (seed T u) lay
            (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
            (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay) ++
          bytesBE 4 (e.2.layers lay).counter)))).1) :
    z.2.hit = true ∨ EncColl z.2.known z.2.base := by
  have hKL := hH.keyLabelled u
  obtain ⟨d, hs, hpay⟩ := encoding_node hKL (h.signed_sigs hH u) he lay
  have hsearched := h.searched _ (h.opened_of_sigs hH he) lay _ d hs
  obtain ⟨k0, -, hc, hck, hvalid, -, hbelow⟩ := encSearch_toNat hs
  have hknown : ∀ k ≤ k0,
      z.2.known (encC u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
        (BitVec.ofNat counterBits k)) =
      some (T (encC u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
        (BitVec.ofNat counterBits k))) := by
    intro k hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsearched k (by rw [hck]; exact hk))
    rw [hv, h.knownT _ v hv]
  have hfirstT : FirstValidT T u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
      (e.2.layers lay).counter := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [encLoT_eq_lab]
      exact hvalid
    · rw [encLoT_eq_lab]
      exact hbelow k (by rw [← hck]; exact hk)
  have hfirst : FirstValid z.2.known u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
      (e.2.layers lay).counter
      (encLoT T u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) (e.2.layers lay).counter) := by
    refine ⟨?_, hfirstT.1, fun k hk => ⟨_, hknown k (by rw [← hck]; exact hk.le), hfirstT.2 k hk⟩⟩
    have h0 := hknown k0 le_rfl
    rw [← hc] at h0
    exact h0
  -- the honest encoding is the encoding node under the counter of the signature
  have hb0 : (Sum.inl (tweakableHashInput (param T u)
      (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
        (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
      (keyMessageH H (param T u) (seed T u) lay
          (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
          (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay) ++
        bytesBE 4 (e.2.layers lay).counter)) : D) =
      build T (ixNode u (.inl (.enc (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
        (e.2.layers lay).counter))) := by
    rw [hpay]
    exact input_of_node rfl rfl
  have hd0 : truncateHash (H (.inl (tweakableHashInput (param T u)
      (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
        (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
      (message ++ bytesBE 4 counter)))).1 =
      encLoT T u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) (e.2.layers lay).counter := by
    rw [hout, hb0, hH.1, encLoT_eq_lab]
    exact truncateHash_label T rfl
  rcases node_or_fresh h.inv.sound u (by trivial) hlog with
    hhit | ⟨u', i', hP', hsite', hpay', hbuild⟩ | hno
  · exact Or.inl hhit
  · obtain ⟨c', rfl⟩ : ∃ c', i' = .inl (.enc (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) c') := by
      rcases Ix.eq_of_tweak (j := .inl (.enc (keyOn (signedDigest H (tablePublicKey T u) e).1 lay)
          (e.2.layers lay).counter)) hsite' rfl with rfl | ⟨key', c1, c2, rfl, hj⟩
      · exact ⟨_, rfl⟩
      · simp only [Sum.inl.injEq, HNode.enc.injEq] at hj
        exact ⟨c1, by rw [hj.1]⟩
    have hx' : truncateHash (H (.inl (tweakableHashInput (param T u)
        (.encoding lay (treeIndexAt (signedDigest H (tablePublicKey T u) e).1 lay)
          (leafIndexAt (signedDigest H (tablePublicKey T u) e).1 lay))
        (message ++ bytesBE 4 counter)))).1 =
        encLoT T u' (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) c' := by
      rw [← hbuild, hH.1, encLoT_eq_lab]
      exact truncateHash_label T rfl
    by_cases hu : u' = u
    · rw [hu] at hpay' hbuild hx'
      by_cases hcc : c' = (e.2.layers lay).counter
      · rw [hcc] at hpay'
        exact absurd (hpay'.symm.trans hpay.symm) hne
      · refine Or.inr ⟨u, _, _, _, hfirst, Or.inl ⟨c', hcc, ?_⟩⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.revealed _ _ hlog
          (ixNode u (.inl (.enc (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) c'))) hbuild
          (encC u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) c')
          (List.mem_map.mpr ⟨.lo, Tag.mem_all _, rfl⟩))
        change z.2.known (encC u (keyOn (signedDigest H (tablePublicKey T u) e).1 lay) c') = _
        rw [hv, h.knownT _ v hv]
        exact congrArg some (hx'.symm.trans hd0)
    · exact absurd (hx'.symm.trans hd0) (hE u u' (Ne.symm hu) hP'.symm _ _ c' hfirstT)
  · refine Or.inr ⟨u, _, _, _, hfirst, Or.inr ⟨param T u, message ++ bytesBE 4 counter, _, ?_, ?_,
      (h.inv.consistent _ _ hlog).2 (fun ⟨b, hb⟩ => hno b hb), hd0⟩⟩
    · rw [List.length_append, hlength,
        show (bytesBE 4 counter).length = 4 from bytesBE_length 4 counter]
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.params u)
      rw [hv, h.knownT _ v hv]
      rfl

/-! ## A forgery at the end of a game -/

/-- **The digest of the forgery is covered**, in the words of the event. -/
theorem EInv.covered (h : EInv T (g, z)) (hH : Compatible T z.1 H) {r : ℕ}
    (forgery : Fin N × SignedMessage) (verified : Bool)
    (hlogged : ∀ input ∈ logH H (messageDigest (tablePublicKey T forgery.1).parameter
      (tablePublicKey T forgery.1).root forgery.2.message forgery.2.signature.randomness :
        OracleComp SchemeHashSpec _), (z.1.log input).isSome = true)
    (hnew : ¬∃ e ∈ sigsOf g forgery.1, e.1 = forgery.2.message ∧
      e.2.randomness = forgery.2.signature.randomness)
    (hreq : g.requests forgery.1 ≤ r)
    (hland : Landed (digestIndex (digestOf H (tablePublicKey T forgery.1) forgery.2.message
      forgery.2.signature.randomness)))
    (hcov : Fors.Covers (openedAt H (tablePublicKey T forgery.1) (sigsOf g forgery.1)
        (digestIndex (digestOf H (tablePublicKey T forgery.1) forgery.2.message
          forgery.2.signature.randomness)))
      (digestLeaves (digestOf H (tablePublicKey T forgery.1) forgery.2.message
        forgery.2.signature.randomness))) :
    Covered r (fun u => tablePublicKey T u) ((forgery, verified), g) z.1.log := by
  have hagree : ∀ x ∈ logH H (messageDigest (tablePublicKey T forgery.1).parameter
      (tablePublicKey T forgery.1).root forgery.2.message forgery.2.signature.randomness :
        OracleComp SchemeHashSpec _), logFun z.1.log x = H x := by
    intro x hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hlogged x hx)
    rw [logFun_of_some hy, hH.2 x y hy]
  obtain ⟨hev, hlg⟩ := evalH_logH_congr _ hagree
  have hdig : digestOf (logFun z.1.log) (tablePublicKey T forgery.1) forgery.2.message
      forgery.2.signature.randomness = digestOf H (tablePublicKey T forgery.1) forgery.2.message
        forgery.2.signature.randomness := hev
  unfold Covered
  dsimp only
  refine ⟨fun input hmem => ?_, ?_, hreq, ?_, ?_⟩
  · rw [hlg] at hmem
    exact hlogged input hmem
  · rintro ⟨entry, hentry, h1, sig, hsig, hR⟩
    exact hnew ⟨(forgery.2.message, sig), mem_sigsOf.mpr ⟨entry, hentry, h1, hsig⟩, rfl, hR⟩
  · rw [hdig]
    exact hland
  · rw [hdig]
    intro κ
    obtain ⟨s, hs, hsκ⟩ := hcov κ
    refine ⟨s, ?_, hsκ⟩
    unfold openedAt Cover.openedAt at hs
    obtain ⟨⟨i0, s0⟩, hmem, rfl⟩ := List.mem_map.mp hs
    rw [List.mem_filter] at hmem
    obtain ⟨hmem, hi⟩ := hmem
    obtain ⟨e, he, hed⟩ := List.mem_map.mp hmem
    have hi' : i0 = digestIndex (digestOf H (tablePublicKey T forgery.1) forgery.2.message
        forgery.2.signature.randomness) := by simpa using hi
    refine List.mem_filterMap.mpr ⟨(forgery.1, i0, s0), ?_, ?_⟩
    · rw [← hed]
      exact h.opened_of_sigs hH he
    · rw [ite_eq_left ⟨rfl, hi'⟩]

/-- **A forgery at the end of a game.** The forgery verifies under every function that extends the
log, with logged inputs only; the game did not answer its request with its signature; and its user
was asked for at most `r` distinct messages. Then a guess at a hidden value was right, or the flag
is set, or a signed encoding has a collision, or the digest of the forgery is covered. -/
theorem EInv.event_of_forgery (hT : Good T) (hE : NoEncClash T) (hb : 0 < keptHeight topLayer)
    {r : ℕ} (h : EInv T (g, z)) (forgery : Fin N × SignedMessage) (verified : Bool)
    (hverify : ∀ H : HashFun, (∀ x y, z.1.log x = some y → H x = y) →
      evalH H (Concrete.verify (tablePublicKey T forgery.1) forgery.2.message forgery.2.signature :
          OracleComp SchemeHashSpec Bool) = true ∧
        ∀ input ∈ logH H (Concrete.verify (tablePublicKey T forgery.1) forgery.2.message
          forgery.2.signature : OracleComp SchemeHashSpec Bool), (z.1.log input).isSome = true)
    (hfresh : ¬∃ e ∈ g.signed, e.1 = (forgery.1, forgery.2.message) ∧
      e.2 = some forgery.2.signature)
    (hreq : g.requests forgery.1 ≤ r) :
    z.2.hit = true ∨ z.1.flag = true ∨ EncColl z.2.known z.2.base ∨
      Covered r (fun u => tablePublicKey T u) ((forgery, verified), g) z.1.log := by
  obtain ⟨u, sm⟩ := forgery
  have hH : Compatible T z.1 (endFun T z.1) := compatible_endFun hT h.inv.consistent
  generalize endFun T z.1 = H at hH
  have hKL := hH.keyLabelled u
  have hpk := publicKeyOf_table hKL
  obtain ⟨hv, hlogged⟩ := hverify H hH.2
  have hin : ∀ x ∈ logH H (Concrete.verify (publicKeyOf H (seed T u)) sm.message sm.signature :
      OracleComp SchemeHashSpec Bool), z.1.log x = some (H x) := by
    intro x hx
    rw [hpk] at hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hlogged x hx)
    rw [hy, hH.2 x y hy]
  have hfresh' : ¬∃ e ∈ sigsOf g u, e.1 = sm.message ∧ e.2 = sm.signature := by
    rintro ⟨e, he, h1, h2⟩
    obtain ⟨entry, hentry, h3, h4⟩ := mem_sigsOf.mp he
    exact hfresh ⟨entry, hentry, by rw [h3, h1], by rw [h4, h2]⟩
  have hv' : evalH H (Concrete.verify (publicKeyOf H (seed T u)) sm.message sm.signature :
      OracleComp SchemeHashSpec Bool) = true := by
    rw [hpk]
    exact hv
  rcases forgery_breaks_or_covered (h.signed_sigs hH u) hb sm.message sm.signature hv' hfresh' with
    hbreak | ⟨hnew, hland, hcov⟩
  · cases hbreak with
    | hashed domain honest payload hhonest hlength hne hmem hout =>
      have hl := hin _ hmem
      rw [hpk] at hl hhonest hout
      rcases flag_of_hashed hT h hH u hhonest hlength hne hl hout with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    | surrogate level hlow hhigh payload hlength hmem hout =>
      have hl := hin _ hmem
      rw [hpk] at hl hout
      rcases flag_of_surrogate h hH u hb hlow hhigh hlength hl hout with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    | hiddenChain index lay c step hhidden hmem =>
      have hl := hin _ hmem
      rw [hpk] at hl
      exact Or.inl (hit_of_hiddenChain h hH u hhidden hl)
    | hiddenSecret index κ leaf hunopened hmem =>
      have hl := hin _ hmem
      rw [hpk] at hl
      exact Or.inl (hit_of_hiddenSecret h hH u hunopened hl)
    | encodingCollision e he lay message counter hlength hne hmem hout =>
      have hl := hin _ hmem
      rw [hpk] at hl hne hout
      rcases encColl_of_collision hE h hH u he lay hlength hne hl hout with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h1))
  · rw [hpk] at hland hcov
    refine Or.inr (Or.inr (Or.inr (h.covered hH (u, sm) verified (fun input hmem => ?_) hnew hreq
      hland hcov)))
    refine hlogged input ?_
    unfold Concrete.verify
    rw [logH_bind]
    exact List.mem_append_left _ hmem

/-! ## The game of a table -/

/-- The invariant holds once the public keys are revealed. -/
theorem einv_start :
    EInv T (({} : GameState N), ((State.init : State D Rng),
      revealAllT T (List.ofFn fun u : Fin N => pkCoords u).flatten
        (Hidden.State.init (κ := Coord N) (R := Val (N := N)) (∅ : Eager.Cache D Rng)))) := by
  have hknown : KnownT T (Hidden.State.init (κ := Coord N) (R := Val (N := N))
      (∅ : Eager.Cache D Rng)).known :=
    fun c v hcv => absurd hcv (by simp [Hidden.State.init])
  have hpk := RevealsT.sequenceFin N fun u => revealsT_revealPublicKey (T := T) u
  refine
    { inv := RevealsT.inv (Pub := PubT T []) hpk (fun c hc => ?_)
        (inv_init (builder N).graph T (PubT T []) ∅)
      knownT := knownT_revealAllT hknown
      revealed := revealed_init _ _ _
      params := fun u => ?_
      landed := fun e he => absurd he List.not_mem_nil
      searched := fun e he => absurd he List.not_mem_nil
      signed := fun H _ entry he => absurd he List.not_mem_nil
      opened_of_signed := fun H _ entry he => absurd he List.not_mem_nil
      signed_of_opened := fun H _ e he => absurd he List.not_mem_nil }
  · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hcs
    exact pub_pkCoords u c hc
  · refine Option.isSome_iff_exists.mpr ⟨_, revealAllT_known_of_mem hknown
      (List.mem_flatten.mpr ⟨pkCoords u, List.mem_ofFn.mpr ⟨u, rfl⟩, ?_⟩)⟩
    unfold pkCoords
    simp

/-- **What the game of a table returns.** Under the simulator with a good table, the game returns
the public keys of the table and an outcome, the invariant holds at the end, and unless the hash
budget was exceeded the game verified the forgery as every function that extends the log does,
with logged inputs only. -/
theorem tableGame_support (hT : Good T) (qH : ℕ) (A : Main N)
    {w : Option ((Fin N → PublicKey) × Outcome N) × SimState N}
    (hw : w ∈ support ((simulateQ (tableSim (builder N).graph T) (tableGame qH A)).run
      (State.init, Hidden.State.init ∅))) :
    ∃ (forgery : Fin N × SignedMessage) (verified : Bool) (g : GameState N),
      w.1 = some (fun u => tablePublicKey T u, ((forgery, verified), g)) ∧ EInv T (g, w.2) ∧
      (g.over = false → ∀ H : HashFun, (∀ x y, w.2.1.log x = some y → H x = y) →
        verified = evalH H (Concrete.verify (tablePublicKey T forgery.1) forgery.2.message
          forgery.2.signature : OracleComp SchemeHashSpec Bool) ∧
        ∀ input ∈ logH H (Concrete.verify (tablePublicKey T forgery.1) forgery.2.message
          forgery.2.signature : OracleComp SchemeHashSpec Bool), (w.2.1.log input).isSome = true) := by
  have hinj : Function.Injective fun u => tablePublicKey T u := injective_tablePublicKey hT
  have hpk := (RevealsT.sequenceFin N fun u => revealsT_revealPublicKey (T := T) u)
    (State.init, Hidden.State.init ∅)
  unfold tableGame at hw
  rw [simulateQ_bind, StateT.run_bind, hpk, pure_bind] at hw
  dsimp only at hw
  rw [ite_eq_left hinj, simulateQ_map, simulateQ_gameSim, StateT.run_map, support_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  -- the run of the adversary
  unfold play at hw'
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw'
  obtain ⟨r1, hr1, hw'⟩ := hw'
  rw [simulateQ_stack, support_map] at hr1
  obtain ⟨⟨forgery, g1, z1⟩, hr1, rfl⟩ := hr1
  have h1 : EInv T (g1, z1) := OracleComp.simulateQ_run_preservesInv _ _
    (preservesInv_game hT qH) _ _ einv_start _ hr1
  -- the verification of the forgery
  dsimp only at hw'
  rw [StateT.run_bind] at hw'
  simp only [StateT.run_pure, bind_pure_comp] at hw'
  rw [simulateQ_map, StateT.run_map, simulateQ_stack, Functor.map_map, support_map] at hw'
  obtain ⟨⟨verified, g2, z2⟩, hr2, rfl⟩ := hw'
  obtain ⟨h2, -, hok⟩ := run_uHash_trace _ (stack (worldHandler (N := N) qH) (gameSim T)) (EInv T)
    (fun σ => σ.2.1.log) (fun σ => σ.1.over = false)
    (fun x s hs r hr => EInv.worldHash hT qH (g := s.1) (z := s.2) hs x hr) h1 hr2
  refine ⟨forgery, verified, g2, rfl, h2, fun hover H hH => ?_⟩
  have hv : verifyProg (tablePublicKey T forgery.1) forgery.2 =
      (Concrete.verify (tablePublicKey T forgery.1) forgery.2.message forgery.2.signature :
        OracleComp SchemeHashSpec Bool) := (verify_eq_liftKeccak _ _ _).symm
  rw [← hv]
  exact (hok hover).2 H hH

/-- **A won game ends in the event.** The game with the keys of a good table without encoding
clashes, under the simulator with the table: if it is won with the request bound `r`, a guess at a
hidden value was right or the game ends in `Event r`. -/
theorem tableWon_event (hb : 0 < keptHeight topLayer) (hT : Good T) (hE : NoEncClash T)
    (qH r : ℕ) (A : Main N) {w : Option ((Fin N → PublicKey) × Outcome N) × SimState N}
    (hw : w ∈ support ((simulateQ (tableSim (builder N).graph T) (tableGame qH A)).run
      (State.init, Hidden.State.init ∅)))
    (hwon : TableWon r w.1) : w.2.2.hit = true ∨ Event r ((w.1, w.2.1), w.2.2) := by
  obtain ⟨forgery, verified, g, hw1, hinv, hver⟩ := tableGame_support hT qH A hw
  obtain ⟨o, ho, hverified, hover, hexh, hfresh⟩ := hwon
  rw [hw1] at ho
  obtain rfl := Option.some.inj ho
  dsimp only at hverified hover hexh hfresh
  subst hverified
  rcases hinv.event_of_forgery hT hE hb forgery true
      (fun H hH => ⟨((hver hover H hH).1).symm, (hver hover H hH).2⟩) hfresh
      (Nat.not_lt.mp hexh) with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, hw1, h1⟩))

/-- **The game of `N` keys, by the event.** From uniform seeds and under the random oracle, the
game is won with the request bound `r` at most as often as: a uniform table is not good or has an
encoding clash (`NoEncClash`); or the game with revealed keys, under the lazy table, ends in
`Event r` or pays for its guesses. -/
theorem average_seededGame_le_event (hb : 0 < keptHeight topLayer) (qH r : ℕ) (A : Main N) :
    Cover.average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won r z.1]) ≤
      Cover.average (fun T : Table N => if Good T ∧ NoEncClash T then (0 : ℝ≥0∞) else 1) +
        expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run
            (State.init, Hidden.State.init ∅))
          (fun w => (if Event r ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) :=
  average_seededGame_le qH r A NoEncClash (Event r) fun _ hT hE _ hw hwon =>
    tableWon_event hb hT hE qH r A hw hwon

end leanSphincs.MultiUser.Core

end
