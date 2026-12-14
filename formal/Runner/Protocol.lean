import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Scheme.Core.Reference

namespace leanSphincs.Runner

open Lean Spec

structure Operations (Key : Type) where
  hashes : Hashes Id
  verify : Bytes → Bytes → Bytes → Bool
  prepare : Bytes → Nat → Bytes × Key
  sign : Key → Bytes → Option Bytes
  wotsCounter : Bytes → Nat → Nat → Nat → Bytes → Nat → Nat → Option (Nat × List Nat)
  verifyTrace : Option (Bytes → Bytes → Bytes → Bool → Json) := none

private def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw s!"invalid hexadecimal character {c}"

def fromHex (input : String) : Except String Bytes :=
  go input.toList []
where
  go : List Char → Bytes → Except String Bytes
  | [], bytes => pure bytes.reverse
  | high :: low :: rest, bytes => do
    let high ← hexDigit high
    let low ← hexDigit low
    go rest ((16 * high + low).toUInt8 :: bytes)
  | _, _ => throw "odd hexadecimal string length"

def toHex (bytes : Bytes) : String :=
  let digit := fun n : Nat ↦ Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.flatMap fun x ↦ [digit (x.toNat / 16), digit (x.toNat % 16)])

private def bytes (request : Json) (name : String) : Except String Bytes := do
  fromHex (← request.getObjValAs? String name)

private def profile (request : Json) : Except String Profile := do
  match ← request.getObjValAs? String "profile" with
  | "standard" => pure .standard
  | "automated" => pure .automated
  | _ => throw "unknown profile"

private def request {Key : Type} (ops : Operations Key) (keys : Array Key) (line : String) :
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
    let pk ← bytes input "pk"
    let message ← bytes input "message"
    let signature ← bytes input "signature"
    pure (toJson (ops.verify pk message signature), keys)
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
    let result := Id.run (Gen.randomizer ops.hashes sk message limit start)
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

/-- One response per input line. Prepared keys belong to this process. -/
def run {Key : Type} (ops : Operations Key) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut keys : Array Key := #[]
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response ←
      match request ops keys line with
      | .ok (result, next) =>
        keys := next
        pure (Json.mkObj [("ok", result)])
      | .error msg => pure (Json.mkObj [("error", toJson msg)])
    output.putStrLn response.compress
    output.flush

end leanSphincs.Runner
