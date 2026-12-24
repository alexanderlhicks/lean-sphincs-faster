import HashSigTools.Runner.Protocol
import Scheme.Core.Reference

namespace leanSphincs.Runner

open Lean Spec HashSigTools.Runner.Protocol

export HashSigTools.Runner.Protocol (fromHex toHex)

structure Operations (Key Signature : Type) where
  hashes : Hashes Id
  signatureFromHex : String → Except String Signature
  verify : Bytes → Bytes → Signature → Bool
  prepare : Bytes → Nat → Bytes × Key
  sign : Key → Bytes → Option Bytes
  randomizer : SecretKey → Bytes → Nat → Nat → Option (Bytes × Nat × List Nat)
  wotsCounter : Bytes → Nat → Nat → Nat → Bytes → Nat → Nat → Option (Nat × List Nat)
  verifyTrace : Option (Bytes → Bytes → Bytes → Bool → Json) := none

def verificationInputWith {σ : Type} (decode : String → Except String σ)
    (request : Json) : Except String (Bytes × Bytes × σ) := do
  let pk ← bytes request "pk"
  let message ← bytes request "message"
  let signature ← decode (← request.getObjValAs? String "signature")
  pure (pk, message, signature)

def verifyRequest {σ : Type} (decode : String → Except String σ)
    (verify : Bytes → Bytes → σ → Bool) (request : Json) : Except String Bool := do
  let (pk, message, signature) ← verificationInputWith decode request
  pure (verify pk message signature)

private def profile (request : Json) : Except String Profile := do
  match ← request.getObjValAs? String "profile" with
  | "standard" => pure .standard
  | "automated" => pure .automated
  | _ => throw "unknown profile"

private def request {Key Signature : Type} (ops : Operations Key Signature) (keys : Array Key) (line : String) :
    Except String (Json × Array Key) := do
  let input ← Json.parse line
  match ← input.getObjValAs? String "op" with
  | "keccak" =>
    let data ← bytes input "data"
    pure (toJson (toHex (Id.run (ops.hashes.keccak256 data))), keys)
  | "shake" =>
    let data ← bytes input "data"
    let length ← input.getObjValAs? Nat "size"
    pure (toJson (toHex (Id.run (ops.hashes.shake256 data length))), keys)
  | "verify" =>
    let accepted ← verifyRequest ops.signatureFromHex ops.verify input
    pure (toJson accepted, keys)
  | "verifyTrace" =>
    let some trace := ops.verifyTrace | throw "trace is available in the reference runner"
    let pk ← bytes input "pk"
    let message ← bytes input "message"
    let signature ← bytes input "signature"
    let full := (input.getObjValAs? Bool "full").toOption.getD false
    pure (trace pk message signature full, keys)
  | "randomizer" =>
    let P ← bytes input "P"
    let root ← bytes input "root"
    let message ← bytes input "message"
    let height ← input.getObjValAs? Nat "height"
    let limit ← input.getObjValAs? Nat "limit"
    let start ← input.getObjValAs? Nat "start"
    let sk : SecretKey := ⟨[], P, [], root, height, [], []⟩
    let result := ops.randomizer sk message limit start
    let encode := fun (R, index, indices) ↦
      Json.mkObj [("R", toJson (toHex R)), ("index", toJson index), ("indices", toJson indices)]
    pure (toJson (result.map encode), keys)
  | "wotsCounter" =>
    let P ← bytes input "P"
    let message ← bytes input "message"
    let layer ← input.getObjValAs? Nat "layer"
    let tree ← input.getObjValAs? Nat "tree"
    let leaf ← input.getObjValAs? Nat "leaf"
    let limit ← input.getObjValAs? Nat "limit"
    let start ← input.getObjValAs? Nat "start"
    let result := ops.wotsCounter P layer tree leaf message limit start
    let encode := fun (counter, digits) ↦ Json.mkObj [("counter", toJson counter), ("digits", toJson digits)]
    pure (toJson (result.map encode), keys)
  | "prepare" =>
    let seed ← bytes input "seed"
    unless seed.length = 32 do throw "expected a 32-byte seed"
    let p ← profile input
    let (pk, key) := ops.prepare seed p.b
    let result := Json.mkObj [("pk", toJson (toHex pk)), ("key", toJson keys.size)]
    pure (result, keys.push key)
  | "sign" =>
    let keyId ← input.getObjValAs? Nat "key"
    let some key := keys[keyId]? | throw "unknown key"
    let message ← bytes input "message"
    pure (toJson ((ops.sign key message).map toHex), keys)
  | _ => throw "unknown operation"

def run {Key Signature : Type} (ops : Operations Key Signature) : IO Unit :=
  HashSigTools.Runner.Protocol.run (request ops) #[]

end leanSphincs.Runner
