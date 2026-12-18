module

public import Proof.MultiUser.Reduction.CoverBound
public import Proof.MultiUser.Reduction.LazyInvariant

@[expose] public section

/-!
# The simulator with the lazy table satisfies the laws of the cover game

`Reduction/CoverBound.lean` bounds the covered digests in the game against every simulator that
satisfies `Laws` and `GameLaws`. Here the simulator is `lazyGame`, with the view `lazyView`:

* the log is the log of the answers of the simulator (`s.1.log`);
* an instance is dead for a user (`Dead`) when a key on its path has all its encodings revealed
  and none of them is valid.

The invariant of the laws is `KInv pk g.opened` (`lazyJ`), the invariant of the game is `LInv pk`.

* `lazyLaws`: a hash call at a logged input answers from the log (`lazyHash_run_logged`); a digest
  call at an input that was not logged is a fresh uniform answer (`lazyHash_run_digest`, `Fresh`); a
  hash call and a walk keep the invariant (`KInv.hash`, `KInv.walk`); a hash call changes the log at
  its input only, a sample, a walk and a tail leave it; nothing hides a revealed value, so the dead
  instances only grow; a tail that is not there leaves its instance dead (a search of a counter
  found no valid encoding, so all encodings of its key are revealed) (`dead_of_tail_none`).
* `lazyGameLaws`: the base randomizer of a request that the game did not answer is not revealed
  (`RandHidden`), so the walk reveals it uniformly and returns it with its bytes reversed, a
  bijection; the keys on the path of an opened index have a first valid encoding
  (`KInv.searched`), so the instance is not dead; the queries keep `LInv`
  (`preservesInv_lazyStack`, `preservesInv_lazyWorld`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel Cover

variable [Params] {N : ℕ}

/-! ## Dead instances -/

/-- **The instance is dead for a user**: a key on its path has all its encodings revealed, and
none of them is valid. -/
def Dead (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (index : Index) : Prop :=
  ∃ lay : Layer, ∀ k < 2 ^ counterBits, ∃ d' : Digest,
    encLo known u (keyOn index lay) (BitVec.ofNat counterBits k) = some d' ∧ ¬ validLo d'

theorem Dead.mono {known known' : ∀ c : Coord N, Option (Val c)} {u : Fin N} {index : Index}
    (h : Dead known u index) (hle : KnownLE known known') : Dead known' u index := by
  obtain ⟨lay, hlay⟩ := h
  refine ⟨lay, fun k hk => ?_⟩
  obtain ⟨d', hd', hv⟩ := hlay k hk
  exact ⟨d', hle _ _ hd', hv⟩

/-- An instance whose keys have a first valid encoding is not dead. -/
theorem not_dead_of_firstValid {known : ∀ c : Coord N, Option (Val c)} {u : Fin N}
    {index : Index} (h : ∀ lay : Layer, ∃ c d, FirstValid known u (keyOn index lay) c d) :
    ¬ Dead known u index := by
  rintro ⟨lay, hlay⟩
  obtain ⟨c, d, hfv⟩ := h lay
  obtain ⟨d', hd', hv⟩ := hlay c.toNat c.isLt
  rw [ofNat_toNat_counter] at hd'
  have hdd : d = d' := Option.some.inj (hfv.1.symm.trans hd')
  exact hv (hdd ▸ hfv.2.1)

/-! ## The view of the simulator -/

/-- **What the cover game reads from the simulator with the lazy table**: its log, and the
instances that are dead for a user (`Dead`). -/
def lazyView : SimView N (SimState N) where
  log s := s.1.log
  dead s := Dead s.2.known

/-- **The invariant of the laws of the lazy simulator**: the invariant of the simulator for the
indices that the game opened. -/
def lazyJ (pk : Fin N → PublicKey) (g : GameState N) (z : SimState N) : Prop :=
  KInv pk g.opened z

theorem deadLE_of_knownLE {z z' : SimState N} (h : KnownLE z.2.known z'.2.known) :
    (lazyView (N := N)).DeadLE z z' :=
  fun _ _ hd => Dead.mono hd h

/-- A hash call with the lazy table changes the log at its input only. -/
theorem log_ne_of_mem_lazyHash {x : D} {z : SimState N} {w : Rng × SimState N}
    (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) (x' : D) (hx : x' ≠ x) :
    w.2.1.log x' = z.1.log x' := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    dsimp only at hw
    rcases hfind : findL hs.known ((builder N).graph.claims x) with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      simp [hashFreshL, Function.update_of_ne hx]
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      simp [hashNodeL, Function.update_of_ne hx]
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rfl

/-- **A tail that is not there leaves its instance dead**: the search of the counter of a key on
its path found no valid encoding, so all the encodings of the key are revealed and none is
valid. -/
theorem dead_of_tail_none {u : Fin N} {index : Index} {sel : Sel} {z : SimState N}
    {w : Tail × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealTail u index sel)).run z))
    (hnone : w.1 = none) : Dead w.2.2.known u index := by
  have hle : KnownLE z.2.known w.2.2.known := knownLE_of_mem_simulateQ_lazySim _ _ hw
  obtain ⟨T₁, hT₁⟩ := exists_knownT w.2.2.known
  have hw₁ := of_mem_lazy_revealTail hw hT₁
  have hst : w.2.2 = revealAllT T₁ (tailCoords T₁ u index sel) z.2 :=
    congrArg (fun a => a.2.2) hw₁
  have hval : w.1 = tableTail T₁ u index sel := congrArg Prod.fst hw₁
  have hknown : ∀ c ∈ tailCoords T₁ u index sel, w.2.2.known c = some (T₁ c) := by
    intro c hc
    rw [hst]
    exact revealAllT_known_of_mem (hT₁.of_le hle) hc
  rw [hval] at hnone
  unfold tableTail tailOf at hnone
  rw [Option.map_eq_none_iff] at hnone
  obtain ⟨lay, hlay⟩ : ∃ lay : Layer,
      encSearch (lab T₁ u) (keyOn index lay) encodingAttemptLimit 0 = none := by
    by_contra hno
    simp only [not_exists] at hno
    have hall : ∀ lay : Layer,
        (encSearch (lab T₁ u) (keyOn index lay) encodingAttemptLimit 0).isSome = true :=
      fun lay => Option.isSome_iff_ne_none.mpr (hno lay)
    unfold Completeness.allSome at hnone
    rw [dite_eq_left hall] at hnone
    exact absurd hnone (by simp)
  refine ⟨lay, fun k hk => ?_⟩
  have hnone' := encSearch_eq_none _ _ _ _ hlay
  have hmem : encC u (keyOn index lay) (BitVec.ofNat counterBits k) ∈
      tailCoords T₁ u index sel := by
    unfold tailCoords
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨lay, rfl⟩, ?_⟩)
    exact mem_searchCoords T₁ u _ _ 0 k (Nat.zero_le _) (by rw [encodingAttemptLimit_eq]; omega)
      fun k' _ hk' => hnone' k' (Nat.zero_le _) (by rw [encodingAttemptLimit_eq]; omega)
  refine ⟨_, hknown _ hmem, ?_⟩
  have h := hnone' k (Nat.zero_le _) (by rw [encodingAttemptLimit_eq]; omega)
  rwa [← encLoT_eq_lab] at h

/-! ## The laws -/

/-- **The simulator with the lazy table satisfies the laws of the cover game**, with the
invariant `KInv pk g.opened`. -/
theorem lazyLaws (pk : Fin N → PublicKey) : Laws lazyView lazyGame pk (lazyJ pk) where
  hash_logged _ s x y _ hlog := by
    obtain ⟨s1, s2⟩ := s
    exact (congrArg (StateT.run · (s1, s2)) (lazyGame_hash x)).trans
      (lazyHash_run_logged (Rng := Rng) _ hlog)
  hash_fresh _ s π hJ hlog := by
    obtain ⟨s1, s2⟩ := s
    have hbase : s2.base (dIn pk π) = none := hJ.fresh _ hlog
    refine ⟨fun y => (⟨Function.update s1.log (dIn pk π) (some y), s1.flag⟩,
      { s2 with base := s2.base.cacheQuery (dIn pk π) y }), ?_, fun y => ⟨rfl, fun _ _ h => h⟩⟩
    exact (congrArg (StateT.run · (s1, s2)) (lazyGame_hash (dIn pk π))).trans
      (lazyHash_run_digest _ _ _ _ hlog hbase)
  hash_mem _ s x w hJ hw := by
    have hw : (w : Rng × SimState N) ∈ support ((lazyHash (builder N).graph x).run s) := by
      rw [← lazyGame_hash (N := N)]
      exact hw
    exact ⟨hJ.hash x hw, (log_of_mem_lazyHash _ hw).2, log_ne_of_mem_lazyHash hw,
      deadLE_of_knownLE (knownLE_of_mem_lazySim (builder N).graph (.inl (.inr x)) hw)⟩
  sample_mem _ _ n w hJ hw := by
    rw [lazyGame_sample] at hw
    have hle := knownLE_of_mem_lazySim (builder N).graph (.inl (.inl n)) hw
    rw [lazySample_run] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, -, rfl⟩ := hw
    exact ⟨rfl, deadLE_of_knownLE hle⟩
  walk_mem _ s u m w hJ hw := by
    rw [lazyGame_walk] at hw
    obtain ⟨hK, hlog, -⟩ := KInv.walk hJ u m hw
    exact ⟨hK, by change w.2.1.log = s.1.log; rw [hlog],
      deadLE_of_knownLE (knownLE_of_mem_simulateQ_lazySim _ _ hw)⟩
  tail_mem _ s u i sel w _ hw := by
    rw [lazyGame_tail] at hw
    obtain ⟨T₁, hT₁⟩ := exists_knownT w.2.2.known
    have hlog : w.2.1 = s.1 := congrArg (fun a => a.2.1) (of_mem_lazy_revealTail hw hT₁)
    exact ⟨by change w.2.1.log = s.1.log; rw [hlog],
      deadLE_of_knownLE (knownLE_of_mem_simulateQ_lazySim _ _ hw),
      fun hnone => dead_of_tail_none hw hnone⟩

/-! ## The game laws -/

/-- The reverse of the bytes of a hash value, as a bijection. -/
def reverseBytesEquiv : Digest ≃ Digest where
  toFun := Completeness.reverseBytes
  invFun := Completeness.reverseBytes
  left_inv := Completeness.reverseBytes_reverseBytes
  right_inv := Completeness.reverseBytes_reverseBytes

/-- **The base randomizer of a message that was not revealed is uniform.** -/
theorem expectedValue_lazyGame_walk (u : Fin N) (m : Message) {z : SimState N}
    (hz : z.2.known (partC (randNode u m) .lo) = none) (f : Randomness → ℝ≥0∞) :
    expectedValue ((lazyGame (.inr (.inl (u, m)))).run z) (fun w => f w.1) = average f := by
  have hl : simulateQ (lazySim (builder N).graph) (reveal (partC (randNode u m) .lo)) =
      lazyReveal (builder N).graph (partC (randNode u m) .lo) := simulateQ_spec_query _ _
  rw [lazyGame_walk]
  unfold revealWalk revealPart
  rw [simulateQ_map, simulateQ_map, hl, StateT.run_map, StateT.run_map, expectedValue_map,
    expectedValue_map, expectedValue_lazyReveal_none _ hz]
  exact (congrArg average (funext fun r =>
    congrArg (fun d => f (Completeness.reverseBytes d)) (asDigest_self r))).trans
      (average_equiv reverseBytesEquiv f)

/-- **The game with the lazy table satisfies the game laws of the cover game**, with the
invariant `LInv pk`. -/
theorem lazyGameLaws (pk : Fin N → PublicKey) (qH : ℕ) :
    GameLaws lazyView lazyGame pk (lazyJ pk) qH (LInv pk) where
  inv_J _ h := h.1
  walk_uniform _ _ u m h hans f := expectedValue_lazyGame_walk u m (h.2 u m hans) f
  alive _ _ h e he := not_dead_of_firstValid (h.1.searched e he)
  pres := preservesInv_lazyStack qH
  pres_world := preservesInv_lazyWorld qH

end leanSphincs.MultiUser.Core

end
