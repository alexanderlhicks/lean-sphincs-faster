module

public import Proof.MultiUser.Unified.Oracle
public import Proof.MultiUser.Cover.Covered
public import Proof.Scheme.Lemmas

@[expose] public section

/-!
# What a forgery against one key does

One key, generated from a seed `seed` under a function `H` in place of the unified oracle
(`keyPairOf`), and a list `signed` of messages with signatures (in the soundness theorem, the
signatures that the signer returns under `H`). The verification of a forgery queries the inputs
`log`. `Breaks H seed signed log` says that one of these queries breaks a hash of the key:

* `hashed`: a Keccak-256 input at the address of an honest hash of the key (`HonestInput`: a chain
  step, the hash of the chain ends, a node of the kept part of a tree or of the spine of the top
  tree, a FORS leaf, a FORS node, the hash of the FORS roots), with a payload of the honest length
  other than the honest payload, whose answer has the honest answer's first `n` bytes;
* `surrogate`: a Keccak-256 input at the node with index `1` at a level of the top tree at or
  above its kept part, whose answer has the first `n` bytes of the surrogate of that level;
* `hiddenChain`: the honest input of a chain step of a WOTS+C key, at a position below the one that
  every listed signature through that key opens in that chain (`ChainHidden`; any position if no
  listed signature goes through the key);
* `hiddenSecret`: the honest input of a FORS leaf whose secret no listed signature opens (no
  selection in `openedAt` at its instance selects it in its tree);
* `encodingCollision`: a Keccak-256 input at the encoding address of a WOTS+C key through which a
  listed signature goes, with an `n`-byte message and a counter, other than the input of the
  honest message with that signature's counter, whose answer has the first `n` bytes of that
  input's answer.

All honest values are computed by the scheme's algorithms under `H` (`evalH`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

variable [Params]

open Concrete

section Keys

variable (H : HashFun)

/-- The public key and the secret key that key generation computes from `seed` under `H`. -/
def keyPairOf (seed : MasterSeed) : PublicKey × Seeded.SecretKey :=
  evalH H (Seeded.keygenFromSeed seed)

/-- The public key of `seed` under `H`. -/
def publicKeyOf (seed : MasterSeed) : PublicKey := (keyPairOf H seed).1

/-- The secret key of `seed` under `H`. -/
def secretKeyOf (seed : MasterSeed) : Seeded.SecretKey := (keyPairOf H seed).2

/-- Every listed signature is the signature that the signer returns for its message, under the
secret key of `seed` and `H`. -/
def Signed (seed : MasterSeed) (signed : List (Message × Signature)) : Prop :=
  ∀ e ∈ signed, evalH H (Seeded.sign (secretKeyOf H seed) e.1) = some e.2

/-- The message digest of a message with a randomizer under a public key, under `H`. -/
def digestOf (pk : PublicKey) (message : Message) (randomness : Randomness) : MessageDigest :=
  evalH H (messageDigest pk.parameter pk.root message randomness)

/-- The index and the FORS selection of the digest of a signed message under its signature's
randomizer, under `H`. -/
def signedDigest (pk : PublicKey) (e : Message × Signature) : Index × (FTree → FLeaf) :=
  (digestIndex (digestOf H pk e.1 e.2.randomness), digestLeaves (digestOf H pk e.1 e.2.randomness))

/-- The FORS selections that the listed signatures open at the instance `index`, in list order. -/
def openedAt (pk : PublicKey) (signed : List (Message × Signature)) (index : Index) :
    List (FTree → FLeaf) :=
  Cover.openedAt (signed.map (signedDigest H pk)) index

end Keys

section Honest

variable (H : HashFun) (parameter : PublicParameter) (seed : MasterSeed)

/-- The chain starts of a WOTS+C key, derived from `seed` under `H`. -/
def otsSecretH (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ChainIndex → Digest :=
  evalH H (Seeded.otsSecrets parameter lay tree leaf seed)

/-- The honest value at position `position` of a chain of a WOTS+C key under `H`: its start walked
`position` steps. -/
def chainValueH (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
    (position : Nat) : Digest :=
  evalH H (chainWalk parameter lay tree leaf chainIdx 0 position
    (otsSecretH H parameter seed lay tree leaf chainIdx))

/-- The honest node `nodeIdx` at level `level` of a layer's tree under `H` (`Seeded.treeNode`). -/
def nodeH (lay : Layer) (tree : TreeIndex) (level nodeIdx : Nat) : Digest :=
  evalH H (Seeded.treeNode parameter lay tree seed level nodeIdx)

/-- The surrogate sibling at a level of the top tree under `H` (`Seeded.surrogates`). -/
def surrogateH (level : Nat) : Digest :=
  evalH H (Seeded.surrogates parameter seed topLayer) level

/-- The node of the spine of the top tree `steps` levels above its kept part under `H`: the root of
the kept part folded with the first `steps` surrogates (`Seeded.spineNode`). -/
def spineH (steps : Nat) : Digest :=
  evalH H (Seeded.spineNode parameter topLayer rootTree (surrogateH H parameter seed)
    (nodeH H parameter seed topLayer rootTree (keptHeight topLayer) 0) steps)

/-- The secrets of a FORS tree, derived from `seed` under `H`. -/
def forsSecretH (index : Index) (κ : FTree) : FLeaf → Digest :=
  evalH H (Seeded.forsSecrets parameter index κ seed)

/-- The honest node `node` at level `level` of a FORS tree under `H` (`Seeded.forsNode`). -/
def forsNodeH (index : Index) (κ : FTree) (level node : Nat) : Digest :=
  evalH H (Seeded.forsNode parameter index κ (forsSecretH H parameter seed index κ) level node)

/-- What a WOTS+C key signs under `H`: the root of the tree below it, or the FORS key
(`Seeded.keyMessage`). -/
def keyMessageH (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : HashInput :=
  evalH H (Seeded.keyMessage parameter seed lay tree leaf)

/-- The honest Keccak-256 hashes of a key under `H`, by address and payload (the input is
`tweakableHashInput parameter domain payload`): a chain step, the hash of the chain ends of a
WOTS+C key, a node of the kept part of a layer's tree (every node below the top layer), a node of
the spine of the top tree, a FORS leaf, a FORS node and the hash of the FORS roots. Keys and trees
are named by an index whose path goes through them. -/
inductive HonestInput : HashDomain → HashInput → Prop
  | chain (index : Index) (lay : Layer) (chainIdx : ChainIndex) (step : ChainStep) :
      HonestInput (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chainIdx step)
        (bytesLE hashBytes (chainValueH H parameter seed lay (treeIndexAt index lay)
          (leafIndexAt index lay) chainIdx step.val))
  | leaf (index : Index) (lay : Layer) :
      HonestInput (.leaf lay (treeIndexAt index lay) (leafIndexAt index lay))
        (leafPayload fun chainIdx => chainValueH H parameter seed lay (treeIndexAt index lay)
          (leafIndexAt index lay) chainIdx (chainLength - 1))
  | node (index : Index) (lay : Layer) (level nodeIdx : Nat) (hlevel : level < keptHeight lay)
      (hnode : nodeIdx < 2 ^ (keptHeight lay - (level + 1))) :
      HonestInput (.node lay (treeIndexAt index lay) (level + 1) nodeIdx)
        (nodePayload (nodeH H parameter seed lay (treeIndexAt index lay) level (2 * nodeIdx))
          (nodeH H parameter seed lay (treeIndexAt index lay) level (2 * nodeIdx + 1)))
  | spine (steps : Nat) (hsteps : keptHeight topLayer + steps < layerHeight topLayer) :
      HonestInput (.node topLayer rootTree (keptHeight topLayer + steps + 1) 0)
        (nodePayload (spineH H parameter seed steps)
          (surrogateH H parameter seed (keptHeight topLayer + steps)))
  | forsLeaf (index : Index) (κ : FTree) (leaf : FLeaf) :
      HonestInput (.forsLeaf index κ leaf)
        (bytesLE hashBytes (forsSecretH H parameter seed index κ leaf))
  | forsNode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
      (hnode : node.val < 2 ^ (forsHeight - (level.val + 1))) :
      HonestInput (.forsNode index κ level node)
        (nodePayload (forsNodeH H parameter seed index κ level.val (2 * node.val))
          (forsNodeH H parameter seed index κ level.val (2 * node.val + 1)))
  | forsRoots (index : Index) :
      HonestInput (.forsRoots index)
        (rootsPayload fun κ => forsNodeH H parameter seed index κ forsHeight 0)

end Honest

section Breaks

variable (H : HashFun) (seed : MasterSeed) (signed : List (Message × Signature))

/-- Step `step` of chain `chainIdx` of the WOTS+C key of layer `lay` on the path of `index` is below
what the listed signatures open: every listed signature whose digest index goes through this key
encodes the key's honest message, under its counter at this layer, to a word whose digit of this
chain is above `step`. -/
def ChainHidden (index : Index) (lay : Layer) (chainIdx : ChainIndex) (step : ChainStep) : Prop :=
  ∀ e ∈ signed, keyAt (signedDigest H (publicKeyOf H seed) e).1 lay = keyAt index lay →
    ∃ word, evalH H (encode (publicKeyOf H seed).parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay)
        (keyMessageH H (publicKeyOf H seed).parameter seed lay (treeIndexAt index lay)
          (leafIndexAt index lay)) (e.2.layers lay).counter) = some word ∧
      step.val < (word chainIdx).val

/-- The queries `log` of a verification break a hash of the key of `seed` under `H`, relative to the
listed signatures (see the module docstring). -/
inductive Breaks (log : List D) : Prop
  | hashed (domain : HashDomain) (honest payload : HashInput)
      (hhonest : HonestInput H (publicKeyOf H seed).parameter seed domain honest)
      (hlength : payload.length = honest.length) (hne : payload ≠ honest)
      (hmem : Sum.inl (tweakableHashInput (publicKeyOf H seed).parameter domain payload) ∈ log)
      (hout : truncateHash (H (.inl (tweakableHashInput (publicKeyOf H seed).parameter domain
          payload))).1 =
        truncateHash (H (.inl (tweakableHashInput (publicKeyOf H seed).parameter domain
          honest))).1)
  | surrogate (level : Nat) (hlow : keptHeight topLayer ≤ level)
      (hhigh : level < layerHeight topLayer) (payload : HashInput)
      (hlength : payload.length = 2 * hashBytes)
      (hmem : Sum.inl (tweakableHashInput (publicKeyOf H seed).parameter
        (.node topLayer rootTree level 1) payload) ∈ log)
      (hout : truncateHash (H (.inl (tweakableHashInput (publicKeyOf H seed).parameter
          (.node topLayer rootTree level 1) payload))).1 =
        surrogateH H (publicKeyOf H seed).parameter seed level)
  | hiddenChain (index : Index) (lay : Layer) (chainIdx : ChainIndex) (step : ChainStep)
      (hhidden : ChainHidden H seed signed index lay chainIdx step)
      (hmem : Sum.inl (tweakableHashInput (publicKeyOf H seed).parameter
        (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chainIdx step)
        (bytesLE hashBytes (chainValueH H (publicKeyOf H seed).parameter seed lay
          (treeIndexAt index lay) (leafIndexAt index lay) chainIdx step.val))) ∈ log)
  | hiddenSecret (index : Index) (κ : FTree) (leaf : FLeaf)
      (hunopened : ¬∃ s ∈ openedAt H (publicKeyOf H seed) signed index, s κ = leaf)
      (hmem : Sum.inl (tweakableHashInput (publicKeyOf H seed).parameter (.forsLeaf index κ leaf)
        (bytesLE hashBytes (forsSecretH H (publicKeyOf H seed).parameter seed index κ leaf))) ∈ log)
  | encodingCollision (e : Message × Signature) (he : e ∈ signed) (lay : Layer)
      (message : HashInput) (counter : Counter) (hlength : message.length = hashBytes)
      (hne : message ++ bytesBE 4 counter ≠
        keyMessageH H (publicKeyOf H seed).parameter seed lay
            (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
            (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay) ++
          bytesBE 4 (e.2.layers lay).counter)
      (hmem : Sum.inl (tweakableHashInput (publicKeyOf H seed).parameter
        (.encoding lay (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
          (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay))
        (message ++ bytesBE 4 counter)) ∈ log)
      (hout : truncateHash (H (.inl (tweakableHashInput (publicKeyOf H seed).parameter
          (.encoding lay (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
            (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay))
          (message ++ bytesBE 4 counter)))).1 =
        truncateHash (H (.inl (tweakableHashInput (publicKeyOf H seed).parameter
          (.encoding lay (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
            (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay))
          (keyMessageH H (publicKeyOf H seed).parameter seed lay
              (treeIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay)
              (leafIndexAt (signedDigest H (publicKeyOf H seed) e).1 lay) ++
            bytesBE 4 (e.2.layers lay).counter)))).1)

end Breaks

end leanSphincs.MultiUser.Core

end
