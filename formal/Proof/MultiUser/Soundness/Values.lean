module

public import Proof.MultiUser.Soundness.Events
public import Proof.MultiUser.Soundness.Bridge
public import Proof.Classification.Signature

@[expose] public section

/-!
# The honest values of `Events.lean` in the one-oracle world

Every honest value of `Events.lean` is computed by a scheme algorithm under `H`. By the bridge of
`Bridge.lean` it is the value of the same algorithm in the one-oracle world, under the Keccak-256
answers `keccakOf H` and the SHAKE256 table `tableOf H`: the form in which the single-user
classification (`Proof/Classification`) states its events. This file records these equalities, and
that the key pair of a seed is the honest key of the single-user proof (`Completeness.honestKey`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

variable [Params]

open Concrete Security Security.Natural

set_option linter.style.haveILetI false

section Keys

variable (H : HashFun) (seed : MasterSeed)

/-- The key pair of a seed under `H` is the honest key of the single-user proof, under the
Keccak-256 answers and the SHAKE256 table of `H`. -/
theorem keyPairOf_eq :
    letI : ShakeTable := tableOf H
    keyPairOf H seed =
      (⟨evalWithAnswerFn (keccakOf H) (Seeded.treeRoot
          (keyParameter (shakePrefix .keys (ShakeTable.fn (keygenHashInput keyTag .keys seed))))
          topLayer rootTree seed : OracleComp HashSpec Digest),
        keyParameter (shakePrefix .keys (ShakeTable.fn (keygenHashInput keyTag .keys seed)))⟩,
      Completeness.honestKey (keccakOf H) seed
        (keyParameter (shakePrefix .keys (ShakeTable.fn (keygenHashInput keyTag .keys seed))))
        (evalWithAnswerFn (keccakOf H) (Seeded.treeRoot
          (keyParameter (shakePrefix .keys (ShakeTable.fn (keygenHashInput keyTag .keys seed))))
          topLayer rootTree seed : OracleComp HashSpec Digest))
        (keyPrf (shakePrefix .keys (ShakeTable.fn (keygenHashInput keyTag .keys seed))))) := by
  letI : ShakeTable := tableOf H
  rw [keyPairOf, evalH_keygenFromSeed]
  exact Completeness.eval_keygenFromSeed_honestKey (keccakOf H) seed _
    (Completeness.eval_deriveKeys _ seed) _ rfl

theorem publicKeyOf_eq :
    publicKeyOf H seed = ⟨(secretKeyOf H seed).root, (secretKeyOf H seed).parameter⟩ := by
  simp only [publicKeyOf, secretKeyOf, keyPairOf_eq]

theorem secretKeyOf_seed : (secretKeyOf H seed).seed = seed := by
  simp only [secretKeyOf, keyPairOf_eq]

theorem keptCorrect_secretKeyOf :
    letI : ShakeTable := tableOf H
    Completeness.KeptCorrect (keccakOf H) (secretKeyOf H seed) := by
  letI : ShakeTable := tableOf H
  rw [secretKeyOf, keyPairOf_eq]
  exact Completeness.keptCorrect_honestKey _ _ _ _ _

theorem root_secretKeyOf :
    letI : ShakeTable := tableOf H
    (secretKeyOf H seed).root = evalWithAnswerFn (keccakOf H)
      (Seeded.treeRoot (secretKeyOf H seed).parameter topLayer rootTree seed :
        OracleComp HashSpec Digest) := by
  letI : ShakeTable := tableOf H
  simp only [secretKeyOf, keyPairOf_eq]

end Keys

section Values

variable (H : HashFun) (parameter : PublicParameter) (seed : MasterSeed)

theorem otsSecretH_eq (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    letI : ShakeTable := tableOf H
    otsSecretH H parameter seed lay tree leaf =
      Completeness.otsSecret (keccakOf H) parameter lay tree leaf seed := by
  letI : ShakeTable := tableOf H
  rw [otsSecretH, evalH_of_table H _ _ (tableHom.map_otsSecrets parameter lay tree leaf seed)]
  exact Completeness.eval_otsSecrets _ _ _ _ _ _

theorem chainValueH_eq (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (position : Nat) :
    letI : ShakeTable := tableOf H
    chainValueH H parameter seed lay tree leaf chainIdx position =
      Chain.honestChain (keccakOf H) parameter lay tree leaf chainIdx
        (Completeness.otsSecret (keccakOf H) parameter lay tree leaf seed chainIdx) position := by
  letI : ShakeTable := tableOf H
  rw [chainValueH, evalH_of_table H _ _ (tableHom.map_chainWalk _ _ _ _ _ _ _ _),
    otsSecretH_eq]
  rfl

theorem nodeH_eq (lay : Layer) (tree : TreeIndex) (level nodeIdx : Nat) :
    letI : ShakeTable := tableOf H
    nodeH H parameter seed lay tree level nodeIdx =
      Completeness.node (keccakOf H) parameter lay tree seed level nodeIdx := by
  letI : ShakeTable := tableOf H
  rw [nodeH, evalH_of_table H _ _ (tableHom.map_treeNode _ _ _ _ _ _)]
  rfl

theorem surrogateH_eq_table :
    letI : ShakeTable := tableOf H
    surrogateH H parameter seed = Completeness.surrogateTable (keccakOf H) parameter seed topLayer := by
  letI : ShakeTable := tableOf H
  funext level
  rw [surrogateH, evalH_of_table H _ _ (tableHom.map_surrogates _ _ _)]
  rfl

theorem surrogateH_eq {level : Nat} (hlow : keptHeight topLayer ≤ level)
    (hhigh : level < layerHeight topLayer) :
    letI : ShakeTable := tableOf H
    surrogateH H parameter seed level = Completeness.surrogateValue parameter seed level := by
  letI : ShakeTable := tableOf H
  rw [surrogateH_eq_table]
  exact Completeness.surrogateTable_apply _ _ _ _ hlow hhigh

theorem spineH_eq (steps : Nat) (hsteps : keptHeight topLayer + steps ≤ layerHeight topLayer) :
    letI : ShakeTable := tableOf H
    spineH H parameter seed steps =
      evalWithAnswerFn (keccakOf H) (Seeded.spineNode parameter topLayer rootTree
        (Completeness.surrogateValue parameter seed)
        (Completeness.node (keccakOf H) parameter topLayer rootTree seed (keptHeight topLayer) 0)
        steps : OracleComp HashSpec Digest) := by
  letI : ShakeTable := tableOf H
  rw [spineH, evalH_of_table H _ _ (tableHom.map_spineNode _ _ _ _ _ _), nodeH_eq]
  congr 1
  apply Completeness.spineNode_congr
  intro t ht
  exact surrogateH_eq H parameter seed (Nat.le_add_right _ _) (by omega)

theorem forsSecretH_eq (index : Index) (κ : FTree) :
    letI : ShakeTable := tableOf H
    forsSecretH H parameter seed index κ =
      Completeness.forsSecretValue (keccakOf H) parameter index κ seed := by
  letI : ShakeTable := tableOf H
  rw [forsSecretH, evalH_of_table H _ _ (tableHom.map_forsSecrets parameter index κ seed)]
  exact Completeness.eval_forsSecrets _ _ _ _ _

theorem forsNodeH_eq (index : Index) (κ : FTree) (level node : Nat) :
    letI : ShakeTable := tableOf H
    forsNodeH H parameter seed index κ level node =
      Completeness.forsNodeValue (keccakOf H) parameter index κ seed level node := by
  letI : ShakeTable := tableOf H
  rw [forsNodeH, evalH_of_table H _ _ (tableHom.map_forsNode _ _ _ _ _ _), forsSecretH_eq]
  rfl

theorem keyMessageH_eq (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    letI : ShakeTable := tableOf H
    keyMessageH H parameter seed lay tree leaf =
      SignatureWitness.keyMessageValue (keccakOf H) parameter seed (lay, tree, leaf) := by
  letI : ShakeTable := tableOf H
  rw [keyMessageH, evalH_of_table H _ _ (tableHom.map_keyMessage _ _ _ _ _)]
  rfl

theorem evalH_encode (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) :
    evalH H (encode parameter lay tree leaf message counter) =
      evalWithAnswerFn (keccakOf H)
        (encode parameter lay tree leaf message counter : OracleComp HashSpec (Option Encoding)) := by
  letI : ShakeTable := tableOf H
  exact evalH_of_table H _ _ (tableHom.map_encode _ _ _ _ _ _)

theorem digestOf_eq (pk : PublicKey) (message : Message) (randomness : Randomness) :
    digestOf H pk message randomness =
      evalWithAnswerFn (keccakOf H)
        (messageDigest pk.parameter pk.root message randomness : OracleComp HashSpec MessageDigest) := by
  letI : ShakeTable := tableOf H
  exact evalH_of_table H _ _ (tableHom.map_messageDigest _ _ _ _)

/-- The digest of a signed message is the verifier's digest of its signature. -/
theorem digestOf_signature (pk : PublicKey) (message : Message) (signature : Signature) :
    digestOf H pk message signature.randomness =
      verificationDigest (keccakOf H) pk message signature :=
  digestOf_eq H pk message signature.randomness

end Values

end leanSphincs.MultiUser.Core

end
