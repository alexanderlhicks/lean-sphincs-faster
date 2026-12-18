module

public import Proof.MultiUser.Reduction.LazyGame
public import Proof.MultiUser.Simulator.LazyReveal

@[expose] public section

/-!
# The reveals of the keys, with the lazy table

The programs that answer the queries to the keys only reveal (`LazyAsTable`). With the lazy table
they return and reveal what they do with any table that has the values revealed at the end: the
public keys (`of_mem_lazy_publicKeys`), the base randomizer of a message (`of_mem_lazy_revealWalk`),
the search of a counter (`of_mem_lazy_revealSearch`) and the tail of a signature
(`of_mem_lazy_revealTail`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ}

/-! ## Sequences of programs that only reveal -/

theorem lazyAsTable_sequenceFin {α : Type} : ∀ (size : ℕ) {f : Fin size → KeyProg N α},
    (∀ i, LazyAsTable (builder N).graph (f i)) →
      LazyAsTable (builder N).graph (sequenceFin f)
  | 0, f, _ => by
    rw [sequenceFin]
    exact LazyAsTable.pure _
  | size + 1, f, h => by
    rw [sequenceFin]
    exact (h 0).bind fun _ => (lazyAsTable_sequenceFin size fun i => h i.succ).bind fun _ =>
      LazyAsTable.pure _

theorem lazyAsTable_sequenceDep : ∀ {size : ℕ} {α : Fin size → Type}
    {f : (i : Fin size) → KeyProg N (Option (α i))},
    (∀ i, LazyAsTable (builder N).graph (f i)) →
      LazyAsTable (builder N).graph (sequenceDep f)
  | 0, α, f, _ => by
    rw [sequenceDep]
    exact LazyAsTable.pure _
  | size + 1, α, f, h => by
    rw [sequenceDep]
    refine (h 0).bind fun first => ?_
    rcases first with _ | first
    · exact LazyAsTable.pure _
    · refine (lazyAsTable_sequenceDep (α := fun i => α i.succ) fun i => h i.succ).bind
        fun rest => ?_
      rcases rest with _ | rest <;> exact LazyAsTable.pure _

/-! ## The programs only reveal -/

theorem lazyAsTable_revealPart (b : Node N) (t : Tag) :
    LazyAsTable (builder N).graph (revealPart b t) :=
  (LazyAsTable.reveal _).map _

theorem lazyAsTable_revealAtom (u : Fin N) (atom : Atom Ix) :
    LazyAsTable (builder N).graph (revealAtom u atom) := by
  cases atom with
  | part i t => exact lazyAsTable_revealPart _ _
  | const value => exact LazyAsTable.pure _

theorem lazyAsTable_revealPublicKey (u : Fin N) :
    LazyAsTable (builder N).graph (revealPublicKey u) :=
  (LazyAsTable.reveal _).bind fun _ => (lazyAsTable_revealAtom u _).bind fun _ =>
    LazyAsTable.pure _

theorem lazyAsTable_revealWalk (u : Fin N) (message : Message) :
    LazyAsTable (builder N).graph (revealWalk u message) :=
  (lazyAsTable_revealPart _ _).map _

theorem lazyAsTable_revealSearch (u : Fin N) (key : KeyAt) : ∀ attempts counter : ℕ,
    LazyAsTable (builder N).graph (revealSearch u key attempts counter)
  | 0, _ => LazyAsTable.pure _
  | attempts + 1, counter => by
    rw [revealSearch]
    refine (lazyAsTable_revealPart _ _).bind fun encoding => ?_
    split
    · exact LazyAsTable.pure _
    · exact lazyAsTable_revealSearch u key attempts (counter + 1)

theorem lazyAsTable_revealLayer (u : Fin N) (index : Index) (lay : Layer)
    (found : Counter × Encoding) :
    LazyAsTable (builder N).graph (revealLayer u index lay found) :=
  (lazyAsTable_sequenceFin _ fun _ => lazyAsTable_revealAtom u _).bind fun _ =>
    (lazyAsTable_sequenceFin _ fun _ => lazyAsTable_revealAtom u _).bind fun _ =>
      LazyAsTable.pure _

theorem lazyAsTable_revealOpening (u : Fin N) (index : Index) (sel : Sel) :
    LazyAsTable (builder N).graph (revealOpening u index sel) :=
  lazyAsTable_sequenceFin _ fun _ => (lazyAsTable_revealAtom u _).bind fun _ =>
    (lazyAsTable_sequenceFin _ fun _ => lazyAsTable_revealAtom u _).bind fun _ =>
      LazyAsTable.pure _

theorem lazyAsTable_revealTail (u : Fin N) (index : Index) (sel : Sel) :
    LazyAsTable (builder N).graph (revealTail u index sel) := by
  unfold revealTail
  refine (lazyAsTable_sequenceFin _ fun lay => lazyAsTable_revealSearch u _ _ _).bind
    fun found => ?_
  split
  · exact LazyAsTable.pure _
  · exact (lazyAsTable_revealOpening u index sel).bind fun _ =>
      (lazyAsTable_sequenceDep fun lay => (lazyAsTable_revealLayer u index lay _).map some).bind
        fun _ => LazyAsTable.pure _

/-! ## What they return and reveal -/

variable {z : SimState N}

/-- **The base randomizer of a message, with the lazy table.** -/
theorem of_mem_lazy_revealWalk {u : Fin N} {message : Message} {w : Randomness × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealWalk u message)).run z))
    {T : Table N} (hT : KnownT T w.2.2.known) :
    w = (tableWalk T u message, z.1, revealAllT T (walkCoords u message) z.2) :=
  (lazyAsTable_revealWalk u message).eq_of_revealsT hw hT (revealsT_revealWalk u message)

/-- **The search of a counter, with the lazy table.** -/
theorem of_mem_lazy_revealSearch {u : Fin N} {key : KeyAt} {attempts counter : ℕ}
    {w : Option (Counter × Encoding) × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (revealSearch u key attempts counter)).run z))
    {T : Table N} (hT : KnownT T w.2.2.known) :
    w = (encSearch (lab T u) key attempts counter, z.1,
      revealAllT T (searchCoords T u key attempts counter) z.2) :=
  (lazyAsTable_revealSearch u key attempts counter).eq_of_revealsT hw hT
    (revealsT_revealSearch u key attempts counter)

/-- **The tail of a signature, with the lazy table.** -/
theorem of_mem_lazy_revealTail {u : Fin N} {index : Index} {sel : Sel} {w : Tail × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph) (revealTail u index sel)).run z))
    {T : Table N} (hT : KnownT T w.2.2.known) :
    w = (tableTail T u index sel, z.1, revealAllT T (tailCoords T u index sel) z.2) :=
  (lazyAsTable_revealTail u index sel).eq_of_revealsT hw hT (revealsT_revealTail u index sel)

/-- **The public keys, with the lazy table.** -/
theorem of_mem_lazy_publicKeys {w : (Fin N → PublicKey) × SimState N}
    (hw : w ∈ support ((simulateQ (lazySim (builder N).graph)
      (sequenceFin fun u : Fin N => revealPublicKey u)).run z))
    {T : Table N} (hT : KnownT T w.2.2.known) :
    w = (fun u => tablePublicKey T u, z.1,
      revealAllT T (List.ofFn fun u : Fin N => pkCoords u).flatten z.2) :=
  (lazyAsTable_sequenceFin N fun u => lazyAsTable_revealPublicKey u).eq_of_revealsT hw hT
    (RevealsT.sequenceFin N fun u => revealsT_revealPublicKey u)

/-- A table that has the revealed values. -/
theorem exists_knownT (known : ∀ c : Coord N, Option (Val c)) : ∃ T : Table N, KnownT T known :=
  ⟨_, knownT_overlay known fun _ => default⟩

end leanSphincs.MultiUser.Core

end
