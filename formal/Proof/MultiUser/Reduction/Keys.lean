module

public import Proof.MultiUser.Reduction.Labelled

@[expose] public section

/-!
# The keys of `N` users in a table

A table holds the seeds of `N` users and the parts of the answers of all their nodes. The keys of a
user are values of the table: its public key (`tablePublicKey`: its parameter and the first `n` bytes
of the top node of its spine), its secret key (`tableSecretKey`), the base randomizer of a message
(`tableWalk`: the first `n` bytes of the answer of the message's randomizer node, bytes reversed) and
the tail of a signature (`tableTail`).

Under a function `H` that answers the nodes of a user by their labels (`KeyLabelled`), key
generation from the user's seed returns its keys (`reads_keygenFromSeed`), and with its secret key the
randomizer and the tail of a signature are those of the table (`reads_deriveRandomizer`,
`reads_signTail`); these algorithms query inputs of nodes of the user only. The function `follow T`
answers every node by its label when different nodes hash different inputs (`Good`). So under an
oracle that answers the input of every node by its label, these algorithms are values of the table
(`simulateQ_keygenFromSeed`, `simulateQ_deriveRandomizer`, `simulateQ_signTail`). Under a good table
different users have different public keys (`injective_tablePublicKey`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete

variable [Params] {N : ℕ}

/-- The public key of a user: its root, the value of the top node of its spine, and its parameter. -/
def tablePublicKey (T : Table N) (u : Fin N) : PublicKey :=
  ⟨atomVal (lab T u) (spineAtom (layerHeight topLayer - keptHeight topLayer)), param T u⟩

/-- The secret key of a user: its seed, its parameter, its root, its key of the randomizers, the
kept nodes of its top tree as `treeNodes` stores them, and its surrogates. -/
noncomputable def tableSecretKey (T : Table N) (u : Fin N) : Seeded.SecretKey where
  seed := seed T u
  parameter := param T u
  root := (tablePublicKey T u).root
  prf := prf T u
  kept := fun z i => atomVal (lab T u) (keptAtom topLayer 0 (keptHeight topLayer) 0 z i)
  surrogates := surOf (label T (ixNode u (.inl .sur)))

/-- The base randomizer of a message of a user: the first `n` bytes of the answer of the message's
randomizer node, bytes reversed. -/
def tableWalk (T : Table N) (u : Fin N) (message : Message) : Randomness :=
  Completeness.reverseBytes (part T (randNode u message) .lo)

/-- The tail of a signature of a user at an index with a selection. -/
def tableTail (T : Table N) (u : Fin N) (index : Index) (sel : Sel) : Tail :=
  tailOf (lab T u) index sel

/-! ## Under a function that answers the nodes of a user by their labels -/

section Labelled

variable {H : HashFun} {T : Table N} {u : Fin N} (hH : KeyLabelled H T u)
include hH

/-- Key generation from the seed of a user: its public key and its secret key. -/
theorem reads_keygenFromSeed :
    Reads H (userInputs T u) (Seeded.keygenFromSeed (seed T u) : OracleComp SchemeHashSpec _)
      (tablePublicKey T u, tableSecretKey T u) := by
  have hkeys : H (build T (keysNode u)) = label T (keysNode u) := hH (.inl ())
  unfold Seeded.keygenFromSeed deriveKeys
  refine Reads.bind (Reads.derive ⟨.inl (), rfl⟩) ?_
  change Reads _ _ (_ >>= _) _
  rw [show (Sum.inr (keygenHashInput keyTag .keys (seed T u)) : D) = build T (keysNode u) from rfl,
    hkeys, keyParameter_shakePrefix, keyPrf_shakePrefix, keyParameter_label, keyPrf_label]
  refine Reads.bind (reads_surrogates hH topLayer) ?_
  refine Reads.bind (reads_treeNodes hH (tree := rootTree) (Nat.two_pow_pos _) (keptHeight topLayer) 0
    le_rfl (Nat.two_pow_pos _)) ?_
  refine Reads.bind (reads_spineNode hH (fun s hs => ?_) rfl _ le_rfl) (Reads.pure _)
  have h := surOf_label (T := T) (u := u) (level := keptHeight topLayer + s) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact h

/-- The base randomizer of a message of a user. -/
theorem reads_deriveRandomizer (message : Message) :
    Reads H (userInputs T u)
      (deriveRandomizer (prf T u) (param T u) message : OracleComp SchemeHashSpec Randomness)
      (tableWalk T u message) := by
  have h : H (build T (randNode u message)) = label T (randNode u message) := hH (.inr (.inr message))
  unfold deriveRandomizer
  refine Reads.bind (Reads.keccak ⟨.inr (.inr message), rfl⟩) ?_
  rw [show (Sum.inl (randomizerHashInput (prf T u) (param T u) message) : D) =
    build T (randNode u message) from rfl, h, truncateHashBE_label T rfl]
  exact Reads.pure _

/-- The authentication path that the signer attaches at a layer, with the secret key of the table. -/
theorem reads_layerPath (index : Index) (lay : Layer) :
    Reads H (userInputs T u)
      (Seeded.layerPath (tableSecretKey T u) lay (treeIndexAt index lay) (leafIndexAt index lay) :
        OracleComp SchemeHashSpec _)
      (fun level => atomVal (lab T u) (pathAtom index lay level.val)) := by
  unfold Seeded.layerPath
  split
  · rename_i hlay
    obtain rfl : lay = topLayer := Fin.ext hlay
    refine (Reads.pure _).congr (funext fun level => ?_)
    rw [pathAtom, ite_eq_left (show topLayer.val = 0 from rfl)]
    simp only [Seeded.keptPath]
    by_cases hk : level.val < keptHeight topLayer
    · rw [ite_eq_left hk, ite_eq_left hk]
      rfl
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact surOf_label (by omega) level.isLt
  · rename_i hlay
    refine (reads_treePath hH hlay (treeIndexAt_lt index lay) (leafIndexAt_lt index lay)).congr
      (funext fun level => ?_)
    simp only [pathAtom, hlay, ↓reduceIte]

/-- The signature of a layer on the path of an index, with the secret key of the table. -/
theorem reads_signLayer (index : Index) (lay : Layer) :
    Reads H (userInputs T u)
      (Seeded.signLayer (tableSecretKey T u) index lay : OracleComp SchemeHashSpec _)
      ((encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0).map
        (layerOf (lab T u) index lay)) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.otsSign
  refine Reads.bind (reads_keyMessage hH (keyOn index lay)) ?_
  refine Reads.bind (reads_otsSignFrom hH (keyOn index lay) encodingAttemptLimit 0) ?_
  rcases encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0 with _ | found
  · exact Reads.pure _
  · exact Reads.bind (reads_layerPath hH index lay) (Reads.pure _)

/-- The tail of a signature, with the secret key of the table. -/
theorem reads_signTail (index : Index) (sel : Sel) :
    Reads H (userInputs T u)
      (signTail (tableSecretKey T u) index sel : OracleComp SchemeHashSpec Tail)
      (tableTail T u index sel) := by
  unfold signTail tableTail tailOf
  refine Reads.bind (reads_forsOpen hH index sel) ?_
  refine Reads.bind (Reads.sequenceDep fun lay => reads_signLayer hH index lay) ?_
  rw [Completeness.allSome_map]
  rcases Completeness.allSome fun lay : Layer =>
      encSearch (lab T u) (keyOn index lay) encodingAttemptLimit 0 with _ | found
  · exact Reads.pure _
  · exact Reads.pure _

end Labelled

/-! ## Distinct public keys -/

/-- The root of a key is a part of `sep`. -/
theorem spineAtom_isPart :
    ∃ j t, spineAtom (layerHeight topLayer - keptHeight topLayer) = .part j t := by
  rcases hs : layerHeight topLayer - keptHeight topLayer with _ | s
  · have hk : keptHeight topLayer = layerHeight topLayer := by
      have := keptHeight_le_layerHeight topLayer
      omega
    exact nodeAtom_isPart (Nat.two_pow_pos _) le_rfl (by rw [hk, Nat.sub_self]; exact Nat.one_pos)
  · have h : s < layerHeight topLayer - keptHeight topLayer := by omega
    exact ⟨_, _, by simp only [spineAtom, dite_eq_left h, loAtom]; rfl⟩

/-- **Under a good table the users have different public keys**: two users with the same parameter
differ in the part of `sep` that is their root. -/
theorem injective_tablePublicKey {T : Table N} (hT : Good T) :
    Function.Injective fun u => tablePublicKey T u := by
  intro u v h
  by_contra huv
  have hP : param T u = param T v := congrArg PublicKey.parameter h
  have hroot := congrArg PublicKey.root h
  obtain ⟨j, t, hj⟩ := spineAtom_isPart
  simp only [tablePublicKey, hj, atomVal] at hroot
  exact (hT.2 u v huv hP).2 (j, t) (mem_sep.mpr (spineAtom_part hj).1) hroot

/-! ## The function that follows a table -/

open scoped Classical in
/-- The function that follows a table: it answers the input of every node by its label. -/
noncomputable def follow (T : Table N) : HashFun :=
  fun x => if h : ∃ b, build T b = x then label T h.choose else default

theorem follow_build {T : Table N} (hT : Good T) (b : Node N) : follow T (build T b) = label T b := by
  have h : ∃ b', build T b' = build T b := ⟨b, rfl⟩
  unfold follow
  rw [dite_eq_left h, injective_build hT h.choose_spec]

theorem keyLabelled_follow {T : Table N} (hT : Good T) (u : Fin N) : KeyLabelled (follow T) T u :=
  fun b => follow_build hT (u, b)

/-- An algorithm that queries inputs of `I` only returns its value when these inputs are answered as
`H` answers them. -/
theorem simulateQ_uHash_of_reads {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl UWorld m) {H : HashFun} {I : Set D} {α : Type}
    {oa : OracleComp SchemeHashSpec α} {v : α} (hr : Reads H I oa v)
    (himpl : ∀ x ∈ I, impl (.inr x) = pure (H x)) : simulateQ impl (simulateQ uHash oa) = pure v := by
  obtain ⟨hv, hlog⟩ := hr
  subst hv
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure, simulateQ_pure, evalH_pure]
  | query_bind t k ih =>
    have hx : callInput t ∈ I := hlog _ (by rw [logH_query_bind]; exact List.mem_cons_self)
    have hq : simulateQ impl (uHash t) = pure (callAnswer t (H (callInput t))) := by
      unfold uHash
      rw [simulateQ_map, simulateQ_spec_query, himpl _ hx, map_pure]
    rw [simulateQ_uHash_query_bind, simulateQ_bind, hq, pure_bind, evalH_query_bind]
    exact ih _ fun x hxl => hlog x (by rw [logH_query_bind]; exact List.mem_cons_of_mem _ hxl)

/-! ## Under an oracle that answers the nodes by their labels -/

section Oracle

variable {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl UWorld m) {T : Table N}
  (hT : Good T) (himpl : ∀ b, impl (.inr (build T b)) = pure (label T b))

include hT himpl

omit [LawfulMonad m] in
theorem impl_follow (u : Fin N) : ∀ x ∈ userInputs T u, impl (.inr x) = pure (follow T x) := by
  rintro x ⟨b, rfl⟩
  rw [himpl, follow_build hT]

/-- **Key generation from the seed of a user** returns the keys of the table. -/
theorem simulateQ_keygenFromSeed (u : Fin N) :
    simulateQ impl (simulateQ uHash (Seeded.keygenFromSeed (seed T u) : OracleComp SchemeHashSpec _)) =
      pure (tablePublicKey T u, tableSecretKey T u) :=
  simulateQ_uHash_of_reads impl (reads_keygenFromSeed (keyLabelled_follow hT u))
    (impl_follow impl hT himpl u)

/-- **The base randomizer of a message** is the one of the table. -/
theorem simulateQ_deriveRandomizer (u : Fin N) (message : Message) :
    simulateQ impl (simulateQ uHash (deriveRandomizer (tableSecretKey T u).prf
      (tableSecretKey T u).parameter message : OracleComp SchemeHashSpec Randomness)) =
      pure (tableWalk T u message) :=
  simulateQ_uHash_of_reads impl (reads_deriveRandomizer (keyLabelled_follow hT u) message)
    (impl_follow impl hT himpl u)

/-- **The tail of a signature** is the one of the table. -/
theorem simulateQ_signTail (u : Fin N) (index : Index) (sel : Sel) :
    simulateQ impl (simulateQ uHash
      (signTail (tableSecretKey T u) index sel : OracleComp SchemeHashSpec Tail)) =
      pure (tableTail T u index sel) :=
  simulateQ_uHash_of_reads impl (reads_signTail (keyLabelled_follow hT u) index sel)
    (impl_follow impl hT himpl u)

end Oracle

end leanSphincs.MultiUser.Core

end
