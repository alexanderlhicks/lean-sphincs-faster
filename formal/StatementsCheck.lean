import leanSphincs
import Audit.Migration

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of one of the two keys is not the
one written here. `#check` and `#print` do not show instance arguments (the key): the `example`s write it.
-/

/-! ## The headline theorems -/

/--
info: leanSphincs.unforgeabilityStandardUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 340000
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityStandardUsers

/--
info: leanSphincs.unforgeabilityAutomatedUsers : leanSphincs.Model.StronglyUnforgeable
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 32610000
  {leanSphincs.Model.QueryKind.direct, leanSphincs.Model.QueryKind.verifier} 143
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.unforgeabilityAutomatedUsers

/--
info: leanSphincs.fixedCostsStandardUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 565258 829
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsStandardUsers

/--
info: leanSphincs.fixedCostsAutomatedUsers : leanSphincs.Model.CostsAtMost
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 144703488 829
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.fixedCostsAutomatedUsers

/--
info: leanSphincs.signingCostStandardUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard) 340000 289468 fun q => (↑q + 1) * 2⁻¹ ^ 144
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostStandardUsers

/--
info: leanSphincs.signingCostAutomatedUsers : leanSphincs.Model.SignsWithin
  (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated) 32610000 297222 fun q => (↑q + 1) * 2⁻¹ ^ 144
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.signingCostAutomatedUsers

/--
info: leanSphincs.correctness : ∀ (profile : leanSphincs.Spec.Profile),
  leanSphincs.Model.Correct (leanSphincs.Spec.scheme profile) fun q => ↑q ^ 2 / 2 ^ 436
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.correctness

/--
info: @leanSphincs.randomPermutationModelEquiv : ∀ {α : Type}
  (game : OracleComp leanSphincs.Model.RandomPermutationOracles α),
  leanSphincs.Model.runWithRandomPermutation game =ᵈ do
    let σ ← leanSphincs.Model.uniformPermutation
    simulateQ (leanSphincs.Model.permutationImpl σ) game
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.randomPermutationModelEquiv

/--
info: @leanSphincs.randomPermutationModelEquiv_prEvent : ∀ {α : Type}
  (game : OracleComp leanSphincs.Model.RandomPermutationOracles α) (p : α → Prop),
  Pr{let x ← leanSphincs.Model.runWithRandomPermutation game}[p x] =
    Pr{let x ←
          do
            let σ ← leanSphincs.Model.uniformPermutation
            simulateQ (leanSphincs.Model.permutationImpl σ) game}[p x]
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.randomPermutationModelEquiv_prEvent

/-! Executable implementation of the byte specification. -/

section Implementation

open leanSphincs

example (seed : List UInt8) (height : Nat) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600)
      (Spec.keygen seed height) = .ok (Id.run (Spec.Gen.keygen Fast.hashes seed height)) :=
  Implementation.keygen_eq_reviewed seed height

example (key : Spec.SecretKey) (message : List UInt8) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600)
      (Spec.sign key message) = .ok (Id.run (Spec.Gen.sign Fast.hashes key message)) :=
  Implementation.sign_eq_reviewed key message

example (seed : List UInt8) (height : Nat) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed height) =
      .ok ((Fast.prepare seed height).map id Fast.PreparedKey.toSecretKey) :=
  Implementation.prepare_eq_reviewed seed height

example (parallel : Bool) (seed : List UInt8) (height : Nat) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed height) =
      .ok ((Fast.prepareUsing parallel seed height).map id Fast.PreparedKey.toSecretKey) :=
  Implementation.prepareUsing_eq_reviewed parallel seed height

example (key : Fast.PreparedKey) (message : List UInt8) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key.toSecretKey message) =
      .ok (Fast.signPrepared key message) :=
  Implementation.prepared_sign_eq_reviewed key message

example {F : Type → Type} [Monad F] (hashes : Spec.Hashes F)
    (pk message signature : List UInt8) :
    Fast.Driver.verifyWith hashes List.length (fun xs n ↦ xs.take n) (fun xs n ↦ xs.drop n) id (· == ·)
      (Spec.Gen.verifyLayer hashes) (Spec.Gen.forsPkFromSig hashes) pk message signature =
      Spec.Gen.verify hashes pk message signature :=
  Fast.driver_eq_reference hashes pk message signature

example (key : Spec.SecretKey) (message : List UInt8) (limit start : Nat) :
    Id.run (Spec.Gen.randomizer Fast.hashes key message limit start) =
      Id.run (Spec.Gen.randomizer Implementation.referenceHashes key message limit start) :=
  Implementation.randomizer_eq key message limit start

example (key : Spec.SecretKey) (message : List UInt8) (limit start : Nat) :
    Fast.randomizer key message limit start =
      Id.run (Spec.Gen.randomizer Implementation.referenceHashes key message limit start) :=
  Implementation.fast_randomizer_eq key message limit start

example (P : List UInt8) (layer tree leaf : Nat) (message : List UInt8) (limit start : Nat) :
    Fast.wotsCounter P layer tree leaf message limit start =
      Id.run (Spec.Gen.wotsCounter Implementation.referenceHashes P layer tree leaf message limit start) :=
  Implementation.wotsCounter_eq P layer tree leaf message limit start

example (data : List UInt8) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600)
      (Spec.keccak256 data) = .ok (Id.run (Fast.hashes.keccak256 data)) :=
  Implementation.keccak256_eq_reviewed data

example (data : List UInt8) (size : Nat) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600)
      (Spec.shake256 data size) = .ok (Id.run (Fast.hashes.shake256 data size)) :=
  Implementation.shake256_eq_reviewed data size

example (pk message signature : List UInt8) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600)
      (Spec.verify pk message signature) = .ok (Fast.verify pk message signature) :=
  Implementation.verify_eq_reviewed pk message signature

example (pk message : List UInt8) (signature : ByteArray) :
    simulateQ (Spec.Forward.forwardOnly Keccak.keccakF1600)
      (Spec.verify pk message signature.data.toList) = .ok (Fast.verifyBuffer pk message signature) :=
  Implementation.verifyBuffer_eq_reviewed pk message signature

example (pk message signature : List UInt8) :
    Fast.verify pk message signature =
      Id.run (Spec.Gen.verify Implementation.referenceHashes pk message signature) :=
  Implementation.verify_eq pk message signature

example (P value : List UInt8) (layer tree leaf chainIndex start stop : Nat) :
    Fast.chain P layer tree leaf chainIndex value start stop =
      Spec.Gen.chain Fast.hashes P layer tree leaf chainIndex value start stop :=
  Fast.chain_eq P value layer tree leaf chainIndex start stop

example (pk message signature : List UInt8) :
    Spec.Gen.verify Implementation.referenceHashes pk message signature =
      Spec.Gen.verify (Spec.Forward.hashesOf Keccak.keccakF1600) pk message signature :=
  congrArg (fun hashes ↦ Spec.Gen.verify hashes pk message signature) Implementation.reference_hashes_eq

example (f : Model.KeccakState → Model.KeccakState) (pk message signature : List UInt8) :
    simulateQ (Spec.Forward.forwardOnly f) (Spec.verify pk message signature) =
      .ok (Id.run (Spec.Gen.verify (Spec.Forward.hashesOf f) pk message signature)) :=
  Implementation.simulateQ_verify f pk message signature

example (f : Model.KeccakState → Model.KeccakState) (seed : List UInt8) (height : Nat) :
    simulateQ (Spec.Forward.forwardOnly f) (Spec.keygen seed height) =
      .ok (Id.run (Spec.Gen.keygen (Spec.Forward.hashesOf f) seed height)) :=
  Implementation.simulateQ_keygen f seed height

example (f : Model.KeccakState → Model.KeccakState) (key : Spec.SecretKey) (message : List UInt8) :
    simulateQ (Spec.Forward.forwardOnly f) (Spec.sign key message) =
      .ok (Id.run (Spec.Gen.sign (Spec.Forward.hashesOf f) key message)) :=
  Implementation.simulateQ_sign f key message

example (seed : List UInt8) (height : Nat) :
    OracleComp.AllQueriesSatisfy (Spec.keygen seed height) Spec.ForwardQueries.IsForward :=
  Implementation.keygen_only_forward seed height

example (key : Spec.SecretKey) (message : List UInt8) :
    OracleComp.AllQueriesSatisfy (Spec.sign key message) Spec.ForwardQueries.IsForward :=
  Implementation.sign_only_forward key message

example (pk message signature : List UInt8) :
    OracleComp.AllQueriesSatisfy (Spec.verify pk message signature) Spec.ForwardQueries.IsForward :=
  Implementation.verify_only_forward pk message signature

end Implementation

/-! The scheme of the security and correctness theorems is the one of `Scheme/Spec.lean`. -/

example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).generateKeys = fun seed ↦ leanSphincs.Spec.keygen seed.toList p.b := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).sign = fun sk m ↦ leanSphincs.Spec.sign sk m.toList := rfl
example (p : leanSphincs.Spec.Profile) :
    (leanSphincs.Spec.scheme p).verify = fun pk m signature ↦ leanSphincs.Spec.verify pk m.toList signature := rfl
example : leanSphincs.Spec.Profile.standard.b = 10 ∧ leanSphincs.Spec.Profile.automated.b = 18 := ⟨rfl, rfl⟩

/-- Signing: for a message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and at most
the signature limit of signing requests, the signer returns a signature within that many permutation
calls, except with probability `(q + 1) · 2^-144`. -/
example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.standard)
    (maxSignings := 340000) (calls := 289468) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 144) :=
  leanSphincs.signingCostStandardUsers

example : leanSphincs.Model.SignsWithin (leanSphincs.Spec.scheme leanSphincs.Spec.Profile.automated)
    (maxSignings := 32610000) (calls := 297222) (failure := fun q ↦ ((q : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ 144) :=
  leanSphincs.signingCostAutomatedUsers

/-! ## The scheme over the permutation

`Proof/Generic/OverPermutation.lean`: each Keccak-256 call is Keccak-256 over `π` and each SHAKE256 call is SHAKE256
over `π` read to the length of the call (50, 648, 18,432 or 144 bytes for the standard users' key). -/

/--
info: def leanSphincs.Rpm.rpmScheme : [inst : leanSphincs.Params] →
  leanSphincs.Model.SignatureScheme leanSphincs.MasterSeed leanSphincs.PublicKey leanSphincs.Seeded.SecretKey
    leanSphincs.Message leanSphincs.Signature :=
fun [leanSphincs.Params] =>
  { sampleSeed := leanSphincs.sampleMasterSeed, generateKeys := fun seed => leanSphincs.Seeded.keygenFromSeed seed,
    sign := fun secretKey message => leanSphincs.Seeded.sign secretKey message,
    verify := fun publicKey message signature => leanSphincs.Concrete.verify publicKey message signature }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Rpm.rpmScheme

/-- The same with the hashes written: the algorithms run over the model's oracles, Keccak-256 and SHAKE256 being
the sponges over `π`. -/
example (P : leanSphincs.Params) :
    @leanSphincs.Rpm.rpmScheme P =
      { sampleSeed := leanSphincs.sampleMasterSeed
        generateKeys := fun seed ↦ @leanSphincs.Seeded.keygenFromSeed P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation (@leanSphincs.Rpm.shakeOverPermutation P) seed
        sign := fun secretKey message ↦ @leanSphincs.Seeded.sign P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation (@leanSphincs.Rpm.shakeOverPermutation P) secretKey message
        verify := fun publicKey message signature ↦ @leanSphincs.Concrete.verify P (OracleComp leanSphincs.Model.RandomPermutationOracles) _
          leanSphincs.Rpm.keccakOverPermutation publicKey message signature } :=
  rfl

/--
info: inductive leanSphincs.ShakeRead : Type
number of parameters: 0
constructors:
leanSphincs.ShakeRead.keys : leanSphincs.ShakeRead
leanSphincs.ShakeRead.chains : leanSphincs.ShakeRead
leanSphincs.ShakeRead.leaves : leanSphincs.ShakeRead
leanSphincs.ShakeRead.surrogates : leanSphincs.ShakeRead
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead

/--
info: def leanSphincs.ShakeRead.bytes : [leanSphincs.Params] → leanSphincs.ShakeRead → ℕ :=
fun [leanSphincs.Params] x =>
  match x with
  | leanSphincs.ShakeRead.keys => leanSphincs.hashBytes + 32
  | leanSphincs.ShakeRead.chains => leanSphincs.hashBytes * leanSphincs.numChains
  | leanSphincs.ShakeRead.leaves => leanSphincs.hashBytes * 2 ^ leanSphincs.forsHeight
  | leanSphincs.ShakeRead.surrogates => leanSphincs.hashBytes * (leanSphincs.totalHeight - leanSphincs.subtreeHeight)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.ShakeRead.bytes

example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .keys = 50 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .chains = 648 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .leaves = 18432 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.standardUsersKey .surrogates = 144 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .keys = 50 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .chains = 648 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .leaves = 18432 := rfl
example : @leanSphincs.ShakeRead.bytes leanSphincs.automatedUsersKey .surrogates = 0 := rfl

/-! ## The model

Every definition of `Model/`, first the random permutation model (`Model/RandomPermutationModel.lean`). -/

/--
info: @[reducible] def leanSphincs.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.KeccakState

example : leanSphincs.Model.KeccakState = leanSphincs.KeccakState := rfl

/--
info: inductive leanSphincs.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanSphincs.Model.PermutationQuery.forward : {S : Type} → S → leanSphincs.Model.PermutationQuery S
leanSphincs.Model.PermutationQuery.inverse : {S : Type} → S → leanSphincs.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationQuery

/--
info: @[reducible] def leanSphincs.Model.permutationOracleSpec : (S : Type) →
  OracleSpec (leanSphincs.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationOracleSpec

/--
info: @[reducible] def leanSphincs.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.PermutationEdges

/--
info: @leanSphincs.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.forwardLookup

example {S : Type} [DecidableEq S] (x : S) : leanSphincs.Model.forwardLookup ([] : leanSphincs.Model.PermutationEdges S) x = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (x : S) :
    leanSphincs.Model.forwardLookup ((a, b) :: E) x = if a = x then some b else leanSphincs.Model.forwardLookup E x := rfl

/--
info: @leanSphincs.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanSphincs.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Model.inverseLookup

example {S : Type} [DecidableEq S] (y : S) : leanSphincs.Model.inverseLookup ([] : leanSphincs.Model.PermutationEdges S) y = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanSphincs.Model.PermutationEdges S) (y : S) :
    leanSphincs.Model.inverseLookup ((a, b) :: E) y = if b = y then some a else leanSphincs.Model.inverseLookup E y := rfl

/--
info: def leanSphincs.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformAvoiding

/--
info: def leanSphincs.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanSphincs.Model.permutationOracleSpec S)
          (StateT (leanSphincs.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanSphincs.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanSphincs.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.snd E)
  | leanSphincs.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanSphincs.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanSphincs.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutation

/--
info: def leanSphincs.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCostAtMost

/--
info: @[reducible] def leanSphincs.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanSphincs.Model.PermutationQuery leanSphincs.Model.KeccakState) :=
unifSpec + leanSphincs.Model.permutationOracleSpec leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.RandomPermutationOracles

/--
info: def leanSphincs.Model.permutationCallCost : leanSphincs.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationCallCost

/--
info: def leanSphincs.Model.queryPermutation : leanSphincs.Model.KeccakState →
  OracleComp leanSphincs.Model.RandomPermutationOracles leanSphincs.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanSphincs.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.queryPermutation

/--
info: def leanSphincs.Model.lazyRandomPermutationOracles : QueryImpl leanSphincs.Model.RandomPermutationOracles
  (StateT (leanSphincs.Model.PermutationEdges leanSphincs.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanSphincs.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.lazyRandomPermutationOracles

/--
info: def leanSphincs.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanSphincs.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanSphincs.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.runWithRandomPermutation

/--
info: def leanSphincs.Model.permutationImpl : Equiv.Perm leanSphincs.Model.KeccakState →
  QueryImpl leanSphincs.Model.RandomPermutationOracles ProbComp :=
fun σ x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr (leanSphincs.Model.PermutationQuery.forward x) => pure (σ x)
  | Sum.inr (leanSphincs.Model.PermutationQuery.inverse y) => pure ((Equiv.symm σ) y)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.permutationImpl

/--
info: def leanSphincs.Model.uniformPermutation : ProbComp (Equiv.Perm leanSphincs.Model.KeccakState) :=
$ᵗ Equiv.Perm leanSphincs.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.uniformPermutation

/-! A signature scheme over the model's oracles (`Model/SignatureScheme.lean`). -/

/--
info: structure leanSphincs.Model.SignatureScheme (Seed PublicKey SecretKey Message Signature : Type) : Type
number of parameters: 5
fields:
  leanSphincs.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanSphincs.Model.SignatureScheme.generateKeys : Seed →
      OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanSphincs.Model.SignatureScheme.sign : SecretKey →
      Message → OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature)
  leanSphincs.Model.SignatureScheme.verify : PublicKey →
      Message → Signature → OracleComp leanSphincs.Model.RandomPermutationOracles Bool
constructor:
  leanSphincs.Model.SignatureScheme.mk {Seed PublicKey SecretKey Message Signature : Type} (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanSphincs.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Message → OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Message → Signature → OracleComp leanSphincs.Model.RandomPermutationOracles Bool) :
    leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignatureScheme

/-! Correctness (`Model/Correctness.lean`). -/

/--
info: def leanSphincs.Model.correctnessGame : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    OracleComp leanSphincs.Model.RandomPermutationOracles (Seed × Message) →
      OracleComp leanSphincs.Model.RandomPermutationOracles Bool :=
fun {Seed PublicKey SecretKey Message Signature} scheme adversary => do
  let __x ← adversary
  match __x with
    | (seed, message) => do
      let __x ← scheme.generateKeys seed
      match __x with
        | (publicKey, secretKey) => do
          let response ← scheme.sign secretKey message
          match response with
            | some signature => scheme.verify publicKey message signature
            | none => pure false
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.correctnessGame

/--
info: def leanSphincs.Model.Correct : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Message Signature} scheme failure =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : OracleComp leanSphincs.Model.RandomPermutationOracles (Seed × Message)),
        leanSphincs.Model.QueryCostAtMost adversary leanSphincs.Model.permutationCallCost q →
          Pr{let accepted ←
                  leanSphincs.Model.runWithRandomPermutation
                      (leanSphincs.Model.correctnessGame scheme adversary)}[accepted = false] ≤
            failure q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.Correct

/-! Strong unforgeability (`Model/SufCma.lean`). -/

/--
info: inductive leanSphincs.Model.QueryKind : Type
number of parameters: 0
constructors:
leanSphincs.Model.QueryKind.sign : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.direct : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.keygen : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.signer : leanSphincs.Model.QueryKind
leanSphincs.Model.QueryKind.verifier : leanSphincs.Model.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryKind

/--
info: @[reducible] def leanSphincs.Model.QueryCounts : Type :=
leanSphincs.Model.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts

/--
info: def leanSphincs.Model.QueryCounts.single : leanSphincs.Model.QueryKind → ℕ → leanSphincs.Model.QueryCounts :=
fun kind n => Pi.single kind n
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.QueryCounts.single

/--
info: def leanSphincs.Model.countedOracles : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    SecretKey →
      QueryImpl (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
        (StateT ((OracleSpec.ofFn fun x => Option Signature).QueryLog × leanSphincs.Model.QueryCounts)
          (OracleComp leanSphincs.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Message Signature} scheme secretKey x =>
  match x with
  | Sum.inl t => do
    modify fun state =>
        (state.1,
          state.2 +
            leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.direct
              (leanSphincs.Model.permutationCallCost t))
    liftM (OracleSpec.query t)
  | Sum.inr message => do
    let __x ←
      liftM (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.sign secretKey message))
    match __x with
      | (answer, calls) => do
        modify fun state =>
            (state.1 ++ [⟨message, answer⟩],
              state.2 + leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.sign 1 +
                leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.signer calls)
        pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.countedOracles

/--
info: def leanSphincs.Model.forgeryGame : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        (PublicKey →
            OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
              (Message × Signature)) →
          OracleComp leanSphincs.Model.RandomPermutationOracles (Bool × leanSphincs.Model.QueryCounts) :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.generateKeys seed)
  match __x with
    | ((publicKey, secretKey), keygenCalls) => do
      let __x ← (simulateQ (leanSphincs.Model.countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
      match __x with
        | ((message, signature), log, counts) => do
          let __x ←
            leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                (scheme.verify publicKey message signature)
          match __x with
            | (verified, verifierCalls) =>
              pure
                (verified && decide ¬∃ entry ∈ log, entry.fst = message ∧ entry.snd = some signature,
                  counts + leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.keygen keygenCalls +
                    leanSphincs.Model.QueryCounts.single leanSphincs.Model.QueryKind.verifier verifierCalls)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.forgeryGame

/--
info: def leanSphincs.Model.advantage : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        (PublicKey →
            OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
              (Message × Signature)) →
          ENNReal :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme adversary =>
  Pr{let result ←
        leanSphincs.Model.runWithRandomPermutation (leanSphincs.Model.forgeryGame scheme adversary)}[result.1 = true]
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.advantage

/--
info: def leanSphincs.Model.HasQueryBound : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        Finset leanSphincs.Model.QueryKind →
          (PublicKey →
              OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
                (Message × Signature)) →
            ℕ → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme mode adversary
    q =>
  Pr{let result ←
          leanSphincs.Model.runWithRandomPermutation
              (leanSphincs.Model.forgeryGame scheme adversary)}[∑ kind ∈ mode, result.2 kind ≤ q] =
    1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.HasQueryBound

/--
info: def leanSphincs.Model.WithinSigningLimit : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        ℕ →
          (PublicKey →
              OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
                (Message × Signature)) →
            Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme maxSignings
    adversary =>
  Pr{let result ←
          leanSphincs.Model.runWithRandomPermutation
              (leanSphincs.Model.forgeryGame scheme
                adversary)}[result.2 leanSphincs.Model.QueryKind.sign ≤ maxSignings] =
    1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.WithinSigningLimit

/--
info: def leanSphincs.Model.StronglyUnforgeable : {Seed PublicKey SecretKey Message Signature : Type} →
  [DecidableEq Message] →
    [DecidableEq Signature] →
      leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
        ℕ → Finset leanSphincs.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Message Signature} [DecidableEq Message] [DecidableEq Signature] scheme maxSignings mode
    securityBits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀
        (adversary :
          PublicKey →
            OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
              (Message × Signature)),
        leanSphincs.Model.WithinSigningLimit scheme maxSignings adversary →
          leanSphincs.Model.HasQueryBound scheme mode adversary q →
            leanSphincs.Model.advantage scheme adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.StronglyUnforgeable

/-! The costs of the honest parties (`Model/Costs.lean`). -/

/--
info: def leanSphincs.Model.withQueryCost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → (ι → ℕ) → OracleComp spec α → OracleComp spec (α × ℕ) :=
fun {ι} {spec} {α} cost oa =>
  OracleComp.construct (fun a => pure (a, 0))
    (fun t x next => do
      let u ← liftM (OracleSpec.query t)
      let r ← next u
      pure (r.1, cost t + r.2))
    oa
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.withQueryCost

/--
info: def leanSphincs.Model.ownCalls : {Message : Type} → leanSphincs.Model.RandomPermutationOracles.Domain ⊕ Message → ℕ :=
fun {Message} x =>
  match x with
  | Sum.inl t => leanSphincs.Model.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.ownCalls

/--
info: def leanSphincs.Model.signingRequests : {Message : Type} →
  leanSphincs.Model.RandomPermutationOracles.Domain ⊕ Message → ℕ :=
fun {Message} x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingRequests

/--
info: def leanSphincs.Model.signingCostGame : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature →
    (PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature) Message) →
      OracleComp leanSphincs.Model.RandomPermutationOracles (Option Signature × ℕ) :=
fun {Seed PublicKey SecretKey Message Signature} scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let message ←
        simulateQ
            (QueryImpl.ofLift leanSphincs.Model.RandomPermutationOracles
                (OracleComp leanSphincs.Model.RandomPermutationOracles) +
              scheme.sign secretKey)
            (adversary publicKey)
      leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost (scheme.sign secretKey message)
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.signingCostGame

/--
info: def leanSphincs.Model.SignsWithin : {Seed PublicKey SecretKey Message Signature : Type} →
  leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature → ℕ → ℕ → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Message Signature} scheme maxSignings calls failure =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey →
        OracleComp (leanSphincs.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature) Message),
    (∀ (publicKey : PublicKey), leanSphincs.Model.QueryCostAtMost (adversary publicKey) leanSphincs.Model.ownCalls q) →
      (∀ (publicKey : PublicKey),
          leanSphincs.Model.QueryCostAtMost (adversary publicKey) leanSphincs.Model.signingRequests maxSignings) →
        Pr{let out ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.signingCostGame scheme adversary)}[out.1 = none ∨ calls < out.2] ≤
          failure q
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.SignsWithin

/--
info: structure leanSphincs.Model.CostsAtMost {Seed PublicKey SecretKey Message Signature : Type}
  (scheme : leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature)
  (keygenCalls verifyCalls : ℕ) : Prop
number of parameters: 8
fields:
  leanSphincs.Model.CostsAtMost.keygen : ∀ (seed : Seed),
      Pr{let out ←
              leanSphincs.Model.runWithRandomPermutation
                  (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                    (scheme.generateKeys seed))}[keygenCalls < out.2] =
        0
  leanSphincs.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
      Pr{let out ←
              leanSphincs.Model.runWithRandomPermutation
                  (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                    (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
        0
constructor:
  leanSphincs.Model.CostsAtMost.mk {Seed PublicKey SecretKey Message Signature : Type}
    {scheme : leanSphincs.Model.SignatureScheme Seed PublicKey SecretKey Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed),
        Pr{let out ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                      (scheme.generateKeys seed))}[keygenCalls < out.2] =
          0)
    (verify :
      ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
        Pr{let out ←
                leanSphincs.Model.runWithRandomPermutation
                    (leanSphincs.Model.withQueryCost leanSphincs.Model.permutationCallCost
                      (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
          0) :
    leanSphincs.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Model.CostsAtMost

/-! ## The parameters of the two keys -/

example : @leanSphincs.Params.signatureLimit leanSphincs.standardUsersKey = 340000 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.standardUsersKey = 28 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.standardUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.standardUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.standardUsersKey = 20 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.standardUsersKey = 16 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.standardUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.standardUsersKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.standardUsersKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.standardUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.standardUsersKey = 340 := rfl

example : @leanSphincs.Params.signatureLimit leanSphincs.automatedUsersKey = 32610000 := rfl
example : @leanSphincs.Params.totalHeight leanSphincs.automatedUsersKey = 28 := rfl
example : @leanSphincs.Params.numLayers leanSphincs.automatedUsersKey = 3 := rfl
example : @leanSphincs.Params.lowerHeight leanSphincs.automatedUsersKey = 5 := rfl
example : @leanSphincs.Params.subtreeHeight leanSphincs.automatedUsersKey = 28 := rfl
example : @leanSphincs.Params.forsTrees leanSphincs.automatedUsersKey = 16 := rfl
example : @leanSphincs.Params.forsHeight leanSphincs.automatedUsersKey = 10 := rfl
example : @leanSphincs.Params.hashBytes leanSphincs.automatedUsersKey = 18 := rfl
example : @leanSphincs.Params.numChains leanSphincs.automatedUsersKey = 36 := rfl
example : @leanSphincs.Params.winternitzBits leanSphincs.automatedUsersKey = 4 := rfl
example : @leanSphincs.Params.targetSum leanSphincs.automatedUsersKey = 340 := rfl

example : leanSphincs.messageBits = 288 := rfl

/-! ## Signature size, verification and key generation at the two keys

Bytes of a signature, permutations of an accepted verification, and permutations and hash calls of key
generation (`Proof/Configurations.lean`). -/

example (signature : @leanSphincs.Signature leanSphincs.standardUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.standardUsersKey signature).length = 5646 :=
  @leanSphincs.Configurations.size_h28 leanSphincs.standardUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.standardUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.standardUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.standardUsersKey f pk message signature = 829 :=
  @leanSphincs.Configurations.keccak256_h28 leanSphincs.standardUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.standardUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.standardUsersKey)) _ _ _ seed) = 565258 :=
  @leanSphincs.Configurations.keygen_h28_b20 leanSphincs.standardUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.standardUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.standardUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 556041 :=
  @leanSphincs.Configurations.keygenCalls_h28_b20 leanSphincs.standardUsersKey T rfl rfl rfl rfl f seed

example (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey) :
    (@leanSphincs.serializeSignature leanSphincs.automatedUsersKey signature).length = 5646 :=
  @leanSphincs.Configurations.size_h28 leanSphincs.automatedUsersKey rfl rfl rfl rfl signature

example (f : QueryImpl leanSphincs.HashSpec Id) (pk : @leanSphincs.PublicKey leanSphincs.automatedUsersKey)
    (message : leanSphincs.Message) (signature : @leanSphincs.Signature leanSphincs.automatedUsersKey)
    (haccept : evalWithAnswerFn f (@leanSphincs.Concrete.verify leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ pk message signature) = true) :
    @leanSphincs.Cost.verifyCompressions leanSphincs.automatedUsersKey f pk message signature = 829 :=
  @leanSphincs.Configurations.keccak256_h28 leanSphincs.automatedUsersKey rfl rfl rfl rfl f pk message signature haccept

example (f : QueryImpl (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey) Id)
    (seed : leanSphincs.MasterSeed) :
    @leanSphincs.Cost.permutations leanSphincs.automatedUsersKey _ f
      (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
        (OracleComp (@leanSphincs.SchemeHashSpec leanSphincs.automatedUsersKey)) _ _ _ seed) = 144703488 :=
  @leanSphincs.Configurations.keygen_h28_b28 leanSphincs.automatedUsersKey rfl rfl rfl rfl f seed

example (T : @leanSphincs.ShakeTable leanSphincs.automatedUsersKey) (f : QueryImpl leanSphincs.HashSpec Id)
    (seed : leanSphincs.MasterSeed) :
    leanSphincs.Security.Prefix.hashCalls f (@leanSphincs.Seeded.keygenFromSeed leanSphincs.automatedUsersKey
      (OracleComp leanSphincs.HashSpec) _ _ _ seed) = 142344192 :=
  @leanSphincs.Configurations.keygenCalls_h28_b28 leanSphincs.automatedUsersKey T rfl rfl rfl rfl f seed

/-! ## The audited specification (audit pin `28e21de`)

`Audit/Pin28e21de/` is the scheme as the audit reviewed it (`formal/scripts/check_audit_copy.py` checks the
copy against the pin's git blob IDs). This tree's specification computes exactly what it computes: -/

/--
info: leanSphincs.Audit28e21de.Spec.keygen_eq : ∀ (S : leanSphincs.Audit28e21de.Spec.Bytes) (b : ℕ),
  (fun r => (r.1, r.2.current)) <$> leanSphincs.Audit28e21de.Spec.keygen S b = leanSphincs.Spec.keygen S b
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Audit28e21de.Spec.keygen_eq

/--
info: leanSphincs.Audit28e21de.Spec.sign_eq : ∀ (sk : leanSphincs.Audit28e21de.Spec.SecretKey)
  (m : leanSphincs.Audit28e21de.Spec.Bytes),
  leanSphincs.Audit28e21de.Spec.sign sk m = leanSphincs.Spec.sign sk.current m
-/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Audit28e21de.Spec.sign_eq

/-- info: leanSphincs.Audit28e21de.Spec.verify_eq : leanSphincs.Audit28e21de.Spec.verify = leanSphincs.Spec.verify -/
#guard_msgs (whitespace := lax) in
#check @leanSphincs.Audit28e21de.Spec.verify_eq

/--
info: def leanSphincs.Audit28e21de.Spec.SecretKey.current : leanSphincs.Audit28e21de.Spec.SecretKey →
  leanSphincs.Spec.SecretKey :=
fun sk =>
  { S := sk.S, P := sk.P, prf := sk.prf, root := sk.root, b := sk.b, kept := sk.kept, surrogates := sk.surrogates }
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Audit28e21de.Spec.SecretKey.current

/-! The parameters, domain strings, address types and encoders of the specification, by value. -/

example : leanSphincs.Spec.Bytes = List UInt8 := rfl
example : leanSphincs.Model.KeccakState = Vector UInt64 25 := rfl
example : leanSphincs.Spec.N = 18 := rfl
example : leanSphincs.Spec.LAYERS = [5, 5, 18] := rfl
example : leanSphincs.Spec.K = 16 := rfl
example : leanSphincs.Spec.A = 10 := rfl
example : leanSphincs.Spec.V = 36 := rfl
example : leanSphincs.Spec.W = 16 := rfl
example : leanSphincs.Spec.T = 340 := rfl
example : leanSphincs.Spec.MSG_LEN = 36 := rfl
example : leanSphincs.Spec.SIG = 5646 := rfl
example : leanSphincs.Spec.ATTEMPTS = 4294967296 := rfl
example : leanSphincs.Spec.Profile.standard.limit = 340000 := rfl
example : leanSphincs.Spec.Profile.automated.limit = 32610000 := rfl
example : leanSphincs.Spec.TAG = "leanSPHINCS".toUTF8.toList := rfl
example : leanSphincs.Spec.CONTEXT = "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340".toUTF8.toList := rfl
example : leanSphincs.Spec.FRAME = [0x00, 0x28] ++ "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340".toUTF8.toList := rfl
example : (leanSphincs.Spec.CHAIN, leanSphincs.Spec.WOTS_PK, leanSphincs.Spec.TREE, leanSphincs.Spec.FORS_TREE,
    leanSphincs.Spec.FORS_ROOTS, leanSphincs.Spec.WOTS_PRF, leanSphincs.Spec.FORS_PRF, leanSphincs.Spec.ENCODING,
    leanSphincs.Spec.SURROGATE, leanSphincs.Spec.KEYS) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9) := rfl

/--
info: def leanSphincs.Spec.adrs : ℕ → ℕ → ℕ → optParam ℕ 0 → optParam ℕ 0 → optParam ℕ 0 → leanSphincs.Spec.Bytes :=
fun layer tree typ keypair word2 word3 =>
  leanSphincs.Spec.be 1 layer ++ leanSphincs.Spec.be 8 tree ++ leanSphincs.Spec.be 1 typ ++
        leanSphincs.Spec.be 4 keypair ++
      leanSphincs.Spec.be 4 word2 ++
    leanSphincs.Spec.be 4 word3
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.adrs

/--
info: def leanSphincs.Spec.be : ℕ → ℕ → leanSphincs.Spec.Bytes :=
fun width x => List.map (fun i => (x / 256 ^ i).toUInt8) (List.range width).reverse
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.be

/--
info: def leanSphincs.Spec.toNat : leanSphincs.Spec.Bytes → ℕ :=
fun x => List.foldl (fun n byte => 256 * n + byte.toNat) 0 x
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.toNat

/--
info: structure leanSphincs.Spec.SecretKey : Type
number of parameters: 0
fields:
  leanSphincs.Spec.SecretKey.S : leanSphincs.Spec.Bytes
  leanSphincs.Spec.SecretKey.P : leanSphincs.Spec.Bytes
  leanSphincs.Spec.SecretKey.prf : leanSphincs.Spec.Bytes
  leanSphincs.Spec.SecretKey.root : leanSphincs.Spec.Bytes
  leanSphincs.Spec.SecretKey.b : ℕ
  leanSphincs.Spec.SecretKey.kept : List (List leanSphincs.Spec.Bytes)
  leanSphincs.Spec.SecretKey.surrogates : List leanSphincs.Spec.Bytes
constructor:
  leanSphincs.Spec.SecretKey.mk (S P prf root : leanSphincs.Spec.Bytes) (b : ℕ)
    (kept : List (List leanSphincs.Spec.Bytes)) (surrogates : List leanSphincs.Spec.Bytes) : leanSphincs.Spec.SecretKey
-/
#guard_msgs (whitespace := lax) in
#print leanSphincs.Spec.SecretKey

/-! ## The kernel checks every proof

The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
