module

public import Proof.MultiUser.Reduction.EncPotential

@[expose] public section

/-!
# The potential of the collisions with signed encodings, along the search of a counter

The search of the counter of a WOTS+C key (`searchProg`) reveals the first `n` bytes of its
encodings in the order of the counters and stops at the first valid one. It does not raise the
potential `encPot` in expectation (`expectedValue_encPot_searchProg_le`).

If the search was made before, it reveals nothing new. Otherwise no encoding of the key from the
current counter on is revealed and the ones before are not valid (`Mid`), and the potential of the
key is its deposit. A new encoding is uniform. If it is not valid, the search goes on and the
deposit stays. If it is valid, it is the first valid encoding of the key, uniform among the valid
ones, and the potential of the key becomes the indicator that the random oracle gave it under the
address of the encodings of the key: on average over the valid encodings this is the deposit
(`average_search_le`).

Between searches every key with a revealed encoding is searched (`EncOrdered`); a search keeps
this (`EncOrdered.searchProg`), so a sequence of searches does not raise the potential either
(`expectedValue_encPot_searches_le`).

At the start no encoding is revealed and the random oracle gave no answer: the potential is zero
(`encPot_eq_zero`) and no signed encoding has a collision (`not_encColl_of_none`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security leanSphincs.MultiUser.Cover leanSphincs.MultiUser.Sim
  leanSphincs.MultiUser.RandomOracleModel leanSphincs.MultiUser.Hidden Concrete

/-- **A sequence of programs does not raise a potential** that none of them raises in
expectation, from the states of an invariant that each of them keeps. -/
theorem expectedValue_simulateQ_sequenceFin_le {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop) (Φ : σ → ℝ≥0∞) :
    ∀ (n : ℕ) (X : Fin n → OracleComp spec α),
      (∀ i s, I s → ∀ w ∈ support ((simulateQ impl (X i)).run s), I w.2) →
      (∀ i s, I s → expectedValue ((simulateQ impl (X i)).run s) (fun w => Φ w.2) ≤ Φ s) →
      ∀ s, I s →
        expectedValue ((simulateQ impl (sequenceFin X)).run s) (fun w => Φ w.2) ≤ Φ s
  | 0, X, _, _, s, _ => by
    rw [sequenceFin, simulateQ_pure, StateT.run_pure, expectedValue_pure]
  | n + 1, X, hI, hΦ, s, hs => by
    rw [sequenceFin]
    simp only [simulateQ_bind, StateT.run_bind, expectedValue_bind, simulateQ_pure,
      StateT.run_pure, expectedValue_pure]
    refine (expectedValue_mono_of_support fun w hw => ?_).trans (hΦ 0 s hs)
    exact expectedValue_simulateQ_sequenceFin_le impl I Φ n (fun i => X i.succ)
      (fun i => hI i.succ) (fun i => hΦ i.succ) w.2 (hI 0 s hs w hw)

variable [Params] {N : ℕ} {pk : Fin N → PublicKey}
  {known : ∀ c : Coord N, Option (Val c)} {base : Eager.Cache D Rng} {u : Fin N} {key : KeyAt}

/-! ## The search of a counter, in the middle -/

/-- **The search of the counter of a key is at the counter `k`, for the first time**: the
encodings with smaller counters are revealed and not valid, the others are not revealed. -/
structure Mid (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (key : KeyAt) (k : ℕ) :
    Prop where
  below : ∀ k' < k, ∃ d' : Digest,
    encLo known u key (BitVec.ofNat counterBits k') = some d' ∧ ¬ validLo d'
  above : ∀ k', k ≤ k' → k' < 2 ^ counterBits →
    encLo known u key (BitVec.ofNat counterBits k') = none

theorem encC_ofNat_ne {k k' : ℕ} (hk : k < 2 ^ counterBits) (hk' : k' < 2 ^ counterBits)
    (hne : k' ≠ k) :
    encC (N := N) u key (BitVec.ofNat counterBits k') ≠ encC u key (BitVec.ofNat counterBits k) :=
  fun h => hne (by
    have h3 := congrArg BitVec.toNat (encC_inj h).2.2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hk] at h3
    exact h3)

/-- In the middle of its first search a key has no first valid encoding. -/
theorem Mid.not_firstValid {k : ℕ} (h : Mid known u key k) :
    ¬ ∃ c d, FirstValid known u key c d := by
  rintro ⟨c, d, hfv⟩
  rcases Nat.lt_or_ge c.toNat k with hlt | hge
  · obtain ⟨d', hd', hinv⟩ := h.below c.toNat hlt
    rw [ofNat_toNat_counter, hfv.1] at hd'
    rw [← Option.some.inj hd'] at hinv
    exact hinv hfv.2.1
  · have hnone := h.above c.toNat hge c.isLt
    rw [ofNat_toNat_counter, hfv.1] at hnone
    exact absurd hnone (by simp)

/-- A new encoding that is not valid: the search is at the next counter. -/
theorem Mid.update_invalid {k : ℕ} (h : Mid known u key k) (hk : k < 2 ^ counterBits)
    {v : Digest} (hv : ¬ validLo v) :
    Mid (Function.update known (encC u key (BitVec.ofNat counterBits k)) (some v)) u key
      (k + 1) := by
  refine ⟨fun k' hk' => ?_, fun k' hk' hk'' => ?_⟩
  · by_cases hkk : k' = k
    · subst hkk
      exact ⟨v, encLo_update_self _ _ _ _ _, hv⟩
    · obtain ⟨d', hd', hinv⟩ := h.below k' (by omega)
      exact ⟨d', by
        unfold encLo
        rw [Function.update_of_ne (encC_ofNat_ne hk (by omega) hkk)]
        exact hd', hinv⟩
  · unfold encLo
    rw [Function.update_of_ne (encC_ofNat_ne hk hk'' (by omega))]
    exact h.above k' (by omega) hk''

/-- A new encoding that is valid is the first valid encoding of the key. -/
theorem Mid.firstValid_update {k : ℕ} (h : Mid known u key k) (hk : k < 2 ^ counterBits)
    {v : Digest} (hv : validLo v) :
    FirstValid (Function.update known (encC u key (BitVec.ofNat counterBits k)) (some v)) u key
      (BitVec.ofNat counterBits k) v := by
  refine ⟨encLo_update_self _ _ _ _ _, hv, fun k' hk' => ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hk'
  obtain ⟨d', hd', hinv⟩ := h.below k' hk'
  exact ⟨d', by
    unfold encLo
    rw [Function.update_of_ne (encC_ofNat_ne hk (by omega) (by omega))]
    exact hd', hinv⟩

/-- A new first valid encoding collides only with an answer of the random oracle. -/
theorem Mid.keyColl_update {k : ℕ} (h : Mid known u key k) (hk : k < 2 ^ counterBits)
    {v : Digest} (hv : validLo v)
    (hcoll : KeyColl pk (Function.update known (encC u key (BitVec.ofNat counterBits k)) (some v))
      base u key) : Hit pk base u key v := by
  obtain ⟨c₁, d₁, hfv₁, hc⟩ := hcoll
  obtain ⟨hc₁, hd₁⟩ := hfv₁.unique (h.firstValid_update hk hv)
  rw [hc₁, hd₁] at hc
  rcases hc with ⟨c', hc', hk'⟩ | hhit
  · exfalso
    rw [encLo_update_of_ne known (fun h => hc' h.2.2)] at hk'
    rcases Nat.lt_or_ge c'.toNat k with hlt | hge
    · obtain ⟨d', hd', hinv⟩ := h.below c'.toNat hlt
      rw [ofNat_toNat_counter, hk'] at hd'
      rw [← Option.some.inj hd'] at hinv
      exact hinv hv
    · have hnone := h.above c'.toNat hge c'.isLt
      rw [ofNat_toNat_counter, hk'] at hnone
      exact absurd hnone (by simp)
  · exact hhit

/-! ## The potential of a key and of the others -/

/-- The potential: that of a key and that of the others. -/
theorem encPot_eq_add_rest (pk : Fin N → PublicKey) (known : ∀ c : Coord N, Option (Val c))
    (base : Eager.Cache D Rng) (u : Fin N) (key : KeyAt) :
    encPot pk known base = keyPot pk known base u key +
      ∑ uk ∈ Finset.univ.erase (u, key), keyPot pk known base uk.1 uk.2 :=
  (Finset.add_sum_erase Finset.univ (fun uk : Fin N × KeyAt => keyPot pk known base uk.1 uk.2)
    (Finset.mem_univ (u, key))).symm

/-- A new encoding of a key changes the potential of this key only. -/
theorem encPot_update_eq (pk : Fin N → PublicKey) (known : ∀ c : Coord N, Option (Val c))
    (base : Eager.Cache D Rng) (u : Fin N) (key : KeyAt) (c₀ : Counter) (v : Digest) :
    encPot pk (Function.update known (encC u key c₀) (some v)) base =
      keyPot pk (Function.update known (encC u key c₀) (some v)) base u key +
        ∑ uk ∈ Finset.univ.erase (u, key), keyPot pk known base uk.1 uk.2 := by
  rw [encPot_eq_add_rest pk _ base u key]
  refine congrArg _ (Finset.sum_congr rfl fun uk huk => keyPot_congr (fun c' => ?_) fun _ _ => rfl)
  refine encLo_update_of_ne known (fun h => Finset.ne_of_mem_erase huk ?_) v
  exact Prod.ext h.1 h.2.1

open Classical in
/-- **The first valid encoding of a key is uniform among the valid ones**: a uniform encoding
that, if valid, counts as a collision when the random oracle gave it under the address of the
encodings of the key, and that otherwise leaves the deposit, is worth the deposit. -/
theorem average_search_le (pk : Fin N → PublicKey) (base : Eager.Cache D Rng) (u : Fin N)
    (key : KeyAt) :
    average (fun v : Digest => if v ∈ validSet
      then (if Hit pk base u key v then (1 : ℝ≥0∞) else 0)
      else deposit pk base u key) ≤ deposit pk base u key := by
  have h1 : (Finset.univ.filter fun d : Digest => d ∈ validSet) = validSet := by
    ext d
    simp
  have h2 : (Finset.univ.filter fun d : Digest => ¬ d ∈ validSet) = validSetᶜ := by
    ext d
    simp
  unfold average
  refine ENNReal.div_le_of_le_mul ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_boole, nsmul_eq_mul, h1, h2,
    Finset.card_compl]
  have hV : validSet.card ≠ 0 := Finset.card_ne_zero.mpr validSet_nonempty
  have hVM : validSet.card ≤ Fintype.card Digest := Finset.card_le_univ _
  have hmul : (validSet.card : ℝ≥0∞) * deposit pk base u key =
      ((validSet.filter fun d => Hit pk base u key d).card : ℝ≥0∞) := by
    unfold deposit
    exact ENNReal.mul_div_cancel (by exact_mod_cast hV) (ENNReal.natCast_ne_top _)
  rw [← hmul, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hVM, mul_comm]

/-! ## The search of a counter -/

/-- Reveal the first `n` bytes of the encoding of a key of a user with a counter, as a hash value
(`asDigest`). -/
def encReveal (u : Fin N) (key : KeyAt) (c : Counter) :
    Prog D Rng (Coord N) (Val (N := N)) Digest :=
  (fun x : Val (encC u key c) => asDigest x) <$> reveal (encC u key c)

/-- **The search of the counter of a key**: reveal the first `n` bytes of the encodings with the
counters from `counter` on, for at most `attempts` counters, and stop at the first valid one with
its counter and digits. -/
def searchProg (u : Fin N) (key : KeyAt) :
    ℕ → ℕ → Prog D Rng (Coord N) (Val (N := N)) (Option (Counter × Encoding))
  | 0, _ => pure none
  | attempts + 1, counter => do
    let encoding ← encReveal u key (BitVec.ofNat counterBits counter)
    if validLo encoding then pure (some (BitVec.ofNat counterBits counter, digitsOfLo encoding))
    else searchProg u key attempts (counter + 1)

theorem asDigest_val (c : Counter) (r : Val (encC u key c)) : asDigest r = (r : Digest) :=
  asDigest_self r

theorem run_encReveal (c : Counter)
    (z : State D Rng × HState (Coord N) (Val (N := N)) D Rng) :
    (simulateQ (lazySim (builder N).graph) (encReveal u key c)).run z =
      (fun w => (asDigest w.1, w.2)) <$> (lazyReveal (builder N).graph (encC u key c)).run z := by
  have hl : simulateQ (lazySim (builder N).graph) (reveal (encC u key c)) =
      lazyReveal (builder N).graph (encC u key c) := simulateQ_spec_query _ _
  rw [encReveal, simulateQ_map, hl, StateT.run_map]

/-- A reveal of an encoding that was not revealed: a uniform value. -/
theorem expectedValue_encReveal_none {c : Counter}
    {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (hc : encLo z.2.known u key c = none)
    (f : Digest × State D Rng × HState (Coord N) (Val (N := N)) D Rng → ℝ≥0∞) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (encReveal u key c)).run z) f =
      average fun r : Digest => f (r, z.1,
        { z.2 with known := Function.update z.2.known (encC u key c) (some r) }) := by
  rw [run_encReveal, expectedValue_map, expectedValue_lazyReveal_none _ hc]
  exact congrArg average (funext fun r => by
    dsimp only [Function.comp_def]
    rw [asDigest_val])

/-- A reveal of an encoding that was revealed: its value. -/
theorem run_encReveal_some {c : Counter} {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    {r : Digest} (hc : encLo z.2.known u key c = some r) :
    (simulateQ (lazySim (builder N).graph) (encReveal u key c)).run z = pure (r, z.1, z.2) := by
  rw [run_encReveal, lazyReveal_run_some (builder N).graph (c := encC u key c) (r := r) hc, map_pure]
  exact congrArg (fun a : Digest => (pure (a, z.1, z.2) : ProbComp _)) (asDigest_self r)

/-- The search of the counter of a key at the counter `k`: for the first time, or again after a
search that found a counter not below `k`, or again after a search that found none. -/
def SearchAt (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (key : KeyAt) (k : ℕ) : Prop :=
  Mid known u key k ∨ (∃ c d, FirstValid known u key c d ∧ k ≤ c.toNat) ∨
    ∀ k' < 2 ^ counterBits, ∃ d' : Digest,
      encLo known u key (BitVec.ofNat counterBits k') = some d' ∧ ¬ validLo d'

/-- At a counter of a search that was made, the encoding is revealed; if it is not valid, the
search goes on at the next counter. -/
theorem SearchAt.revealed {k : ℕ} (hk : k < 2 ^ counterBits)
    (h : (∃ c d, FirstValid known u key c d ∧ k ≤ c.toNat) ∨
      ∀ k' < 2 ^ counterBits, ∃ d' : Digest,
        encLo known u key (BitVec.ofNat counterBits k') = some d' ∧ ¬ validLo d') :
    ∃ d₀ : Digest, encLo known u key (BitVec.ofNat counterBits k) = some d₀ ∧
      (¬ validLo d₀ → SearchAt known u key (k + 1)) := by
  rcases h with ⟨c, d, hfv, hkc⟩ | hall
  · rcases Nat.lt_or_ge k c.toNat with hlt | hge
    · obtain ⟨d', hd', -⟩ := hfv.2.2 k hlt
      exact ⟨d', hd', fun _ => Or.inr (Or.inl ⟨c, d, hfv, hlt⟩)⟩
    · have hkc' : k = c.toNat := le_antisymm hkc hge
      refine ⟨d, ?_, fun hinv => absurd hfv.2.1 hinv⟩
      rw [hkc', ofNat_toNat_counter]
      exact hfv.1
  · obtain ⟨d₀, hd₀, hinv⟩ := hall k hk
    exact ⟨d₀, hd₀, fun _ => Or.inr (Or.inr hall)⟩

/-- **The search of a counter does not raise the potential** in expectation. -/
theorem expectedValue_encPot_searchProg_le (pk : Fin N → PublicKey) (u : Fin N)
    (key : KeyAt) : ∀ (attempts k : ℕ) (z : State D Rng × HState (Coord N) (Val (N := N)) D Rng),
      k + attempts ≤ 2 ^ counterBits → SearchAt z.2.known u key k →
      expectedValue ((simulateQ (lazySim (builder N).graph) (searchProg u key attempts k)).run z)
        (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base
  | 0, k, z, _, _ => by
    rw [searchProg, simulateQ_pure, StateT.run_pure, expectedValue_pure]
  | attempts + 1, k, z, hk, hs => by
    have hk' : k < 2 ^ counterBits := by omega
    rw [searchProg, simulateQ_bind, StateT.run_bind, expectedValue_bind]
    rcases hs with hmid | hmade
    · -- the encoding is new: a uniform value
      have hnone := hmid.above k le_rfl hk'
      rw [expectedValue_encReveal_none hnone]
      have hD : keyPot pk z.2.known z.2.base u key = deposit pk z.2.base u key := by
        unfold keyPot
        rw [ite_eq_right hmid.not_firstValid]
      rw [encPot_eq_add_rest pk z.2.known z.2.base u key, hD]
      refine (average_mono (g := fun v : Digest =>
        (if v ∈ validSet
          then (open Classical in if Hit pk z.2.base u key v then (1 : ℝ≥0∞) else 0)
          else deposit pk z.2.base u key) +
        ∑ uk ∈ Finset.univ.erase (u, key), keyPot pk z.2.known z.2.base uk.1 uk.2)
        fun v => ?_).trans ?_
      · dsimp only
        by_cases hv : validLo v
        · have hex : ∃ c d, FirstValid
              (Function.update z.2.known (encC u key (BitVec.ofNat counterBits k)) (some v))
                u key c d :=
            ⟨_, _, hmid.firstValid_update hk' hv⟩
          rw [ite_eq_left hv, simulateQ_pure, StateT.run_pure, expectedValue_pure]
          dsimp only
          rw [ite_eq_left (mem_validSet.mpr hv), encPot_update_eq]
          refine add_le_add ?_ le_rfl
          unfold keyPot
          rw [ite_eq_left hex]
          classical
          by_cases hcoll : KeyColl pk
              (Function.update z.2.known (encC u key (BitVec.ofNat counterBits k)) (some v))
                z.2.base u key
          · rw [ite_eq_left hcoll, ite_eq_left (hmid.keyColl_update hk' hv hcoll)]
          · rw [ite_eq_right hcoll]
            exact zero_le
        · have hnotvalid : v ∉ validSet := fun h => hv (mem_validSet.mp h)
          have hmid' := hmid.update_invalid hk' hv
          rw [ite_eq_right hv]
          refine (expectedValue_encPot_searchProg_le pk u key attempts (k + 1)
            (z.1, { z.2 with known :=
              Function.update z.2.known (encC u key (BitVec.ofNat counterBits k)) (some v) })
            (by omega) (Or.inl hmid')).trans ?_
          rw [ite_eq_right hnotvalid]
          dsimp only
          rw [encPot_update_eq]
          refine add_le_add (le_of_eq ?_) le_rfl
          unfold keyPot
          rw [ite_eq_right hmid'.not_firstValid]
      · rw [average_add, average_const]
        exact add_le_add (average_search_le pk z.2.base u key) le_rfl
    · -- the search was made: the encoding is revealed
      obtain ⟨d₀, hd₀, hnext⟩ := SearchAt.revealed hk' hmade
      rw [run_encReveal_some hd₀, expectedValue_pure]
      dsimp only
      by_cases hv : validLo d₀
      · rw [ite_eq_left hv, simulateQ_pure, StateT.run_pure, expectedValue_pure]
      · rw [ite_eq_right hv]
        exact expectedValue_encPot_searchProg_le pk u key attempts (k + 1) z (by omega)
          (hnext hv)

/-! ## Between the searches -/

/-- Every key with a revealed encoding has its search over. -/
def EncOrdered (known : ∀ c : Coord N, Option (Val c)) : Prop :=
  ∀ (u : Fin N) (key : KeyAt) (c : Counter), (encLo known u key c).isSome = true →
    Searched known u key

/-- Between the searches, a search starts for the first time or was made. -/
theorem EncOrdered.searchAt (h : EncOrdered known) (u : Fin N) (key : KeyAt) :
    SearchAt known u key 0 := by
  by_cases hs : Searched known u key
  · rcases hs with ⟨c, d, hfv⟩ | hall
    · exact Or.inr (Or.inl ⟨c, d, hfv, Nat.zero_le _⟩)
    · exact Or.inr (Or.inr hall)
  · refine Or.inl ⟨fun k' hk' => absurd hk' (Nat.not_lt_zero _), fun k' _ _ => ?_⟩
    by_contra hne
    exact hs (h u key _ (Option.isSome_iff_ne_none.mpr hne))

/-- A search to the last counter ends with the key searched, and leaves the encodings of the other
keys. -/
theorem searched_of_mem_searchProg (u : Fin N) (key : KeyAt) :
    ∀ (attempts k : ℕ) (z : State D Rng × HState (Coord N) (Val (N := N)) D Rng),
      k + attempts = 2 ^ counterBits → SearchAt z.2.known u key k →
      ∀ w ∈ support ((simulateQ (lazySim (builder N).graph) (searchProg u key attempts k)).run z),
        Searched w.2.2.known u key ∧ ∀ (u' : Fin N) (key' : KeyAt) (c : Counter),
          (u', key') ≠ (u, key) → encLo w.2.2.known u' key' c = encLo z.2.known u' key' c
  | 0, k, z, hk, hs, w, hw => by
    rw [searchProg, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨?_, fun _ _ _ _ => rfl⟩
    rcases hs with hmid | ⟨c, d, hfv, -⟩ | hall
    · exact Or.inr fun k' hk' => hmid.below k' (by omega)
    · exact Or.inl ⟨c, d, hfv⟩
    · exact Or.inr hall
  | attempts + 1, k, z, hk, hs, w, hw => by
    have hk' : k < 2 ^ counterBits := by omega
    rw [searchProg, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨r, hr, hw⟩ := hw
    rcases hs with hmid | hmade
    · have hnone := hmid.above k le_rfl hk'
      rw [run_encReveal, support_map] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      obtain ⟨-, -, -, -, hrk, hoth, -⟩ := of_mem_support_lazyReveal _ hr'
      have hknown : r'.2.2.known = Function.update z.2.known
          (encC u key (BitVec.ofNat counterBits k)) (some r'.1) := by
        funext d
        by_cases hd : d = encC u key (BitVec.ofNat counterBits k)
        · subst hd
          rw [Function.update_self]
          exact hrk
        · rw [Function.update_of_ne hd]
          exact hoth d hd
      have hother : ∀ (u' : Fin N) (key' : KeyAt) (c : Counter), (u', key') ≠ (u, key) →
          encLo r'.2.2.known u' key' c = encLo z.2.known u' key' c := fun u' key' c hne => by
        rw [hknown]
        exact encLo_update_of_ne _ (fun h => hne (by rw [h.1, h.2.1])) _
      dsimp only at hw
      by_cases hv : validLo (asDigest r'.1)
      · have hv' : validLo (r'.1 : Digest) := by rwa [asDigest_val] at hv
        rw [ite_eq_left hv, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨Or.inl ⟨BitVec.ofNat counterBits k, r'.1, ?_⟩, hother⟩
        rw [hknown]
        exact hmid.firstValid_update hk' hv'
      · have hv' : ¬ validLo (r'.1 : Digest) := by rwa [asDigest_val] at hv
        rw [ite_eq_right hv] at hw
        have hmid' : SearchAt r'.2.2.known u key (k + 1) := by
          rw [hknown]
          exact Or.inl (hmid.update_invalid hk' hv')
        obtain ⟨hsw, how⟩ :=
          searched_of_mem_searchProg u key attempts (k + 1) r'.2 (by omega) hmid' w hw
        exact ⟨hsw, fun u' key' c hne => (how u' key' c hne).trans (hother u' key' c hne)⟩
    · obtain ⟨d₀, hd₀, hnext⟩ := SearchAt.revealed hk' hmade
      rw [run_encReveal_some hd₀, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      dsimp only at hw
      by_cases hv : validLo d₀
      · rw [ite_eq_left hv, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨?_, fun _ _ _ _ => rfl⟩
        rcases hmade with ⟨c, d, hfv, -⟩ | hall
        · exact Or.inl ⟨c, d, hfv⟩
        · exact Or.inr hall
      · rw [ite_eq_right hv] at hw
        exact searched_of_mem_searchProg u key attempts (k + 1) z (by omega) (hnext hv) w hw

theorem encodingAttemptLimit_eq : encodingAttemptLimit = 2 ^ counterBits := rfl

/-- **A full search keeps the order**: after the search of the counter of a key from the counter
zero, every key with a revealed encoding is still searched. -/
theorem EncOrdered.searchProg {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (h : EncOrdered z.2.known) (u : Fin N) (key : KeyAt)
    {w : Option (Counter × Encoding) × State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (searchProg u key encodingAttemptLimit 0)).run z)) : EncOrdered w.2.2.known := by
  obtain ⟨hs, hother⟩ := searched_of_mem_searchProg u key encodingAttemptLimit 0 z
    (Nat.zero_add _) (h.searchAt u key) w hw
  intro u' key' c hc
  by_cases huk : (u', key') = (u, key)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj huk
    exact hs
  · have hk : ∀ c', encLo w.2.2.known u' key' c' = encLo z.2.known u' key' c' :=
      fun c' => hother u' key' c' huk
    rw [hk] at hc
    exact (searched_congr hk).mpr (h u' key' c hc)

/-- **A sequence of full searches does not raise the potential** in expectation, from a state
where every key with a revealed encoding is searched. -/
theorem expectedValue_encPot_searches_le (pk : Fin N → PublicKey) {n : ℕ}
    (keys : Fin n → Fin N × KeyAt) {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (hord : EncOrdered z.2.known) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (sequenceFin fun j =>
        searchProg (keys j).1 (keys j).2 encodingAttemptLimit 0)).run z)
      (fun w => encPot pk w.2.2.known w.2.2.base) ≤ encPot pk z.2.known z.2.base :=
  expectedValue_simulateQ_sequenceFin_le (lazySim (builder N).graph)
    (fun s : State D Rng × HState (Coord N) (Val (N := N)) D Rng => EncOrdered s.2.known)
    (fun s => encPot pk s.2.known s.2.base) n _
    (fun _ _ hs _ hw => hs.searchProg _ _ hw)
    (fun _ s hs => expectedValue_encPot_searchProg_le pk _ _ _ _ s (Nat.zero_add _).le
      (hs.searchAt _ _)) z hord

/-! ## The start -/

/-- Without a revealed encoding and without an answer of the random oracle, the potential is
zero. -/
theorem encPot_eq_zero (pk : Fin N → PublicKey)
    (hk : ∀ (u : Fin N) (key : KeyAt) (c : Counter), encLo known u key c = none)
    (hb : ∀ x, base x = none) : encPot pk known base = 0 := by
  unfold encPot
  refine Finset.sum_eq_zero fun uk _ => ?_
  have hnf : ¬ ∃ c d, FirstValid known uk.1 uk.2 c d := by
    rintro ⟨c, d, hfv⟩
    have h1 := hfv.1
    rw [hk] at h1
    exact absurd h1 (by simp)
  have hcard : ∀ inst : DecidablePred fun d => Hit pk base uk.1 uk.2 d,
      (validSet.filter fun d => Hit pk base uk.1 uk.2 d).card = 0 := fun inst =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun d _ => by
      rintro ⟨payload, y, -, hy, -⟩
      rw [hb] at hy
      exact absurd hy (by simp))
  unfold keyPot
  rw [ite_eq_right hnf]
  unfold deposit
  rw [hcard, Nat.cast_zero, ENNReal.zero_div]

/-- Without a revealed encoding, no signed encoding has a collision. -/
theorem not_encColl_of_none
    (hk : ∀ (u : Fin N) (key : KeyAt) (c : Counter), encLo known u key c = none) :
    ¬ EncColl known base := by
  rintro ⟨u, key, c, d, hfv, -⟩
  have h1 := hfv.1
  rw [hk] at h1
  exact absurd h1 (by simp)

end leanSphincs.MultiUser.Core

end
