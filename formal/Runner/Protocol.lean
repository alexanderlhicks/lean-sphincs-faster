import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Scheme.Core.Reference

namespace leanSphincs.Runner

open Lean Reference

structure Operations where
  hashes : Hashes Id
  verify : Bytes → Bytes → Bytes → Bool

private def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw s!"invalid hexadecimal character {c}"

private def fromHex (input : String) : Except String Bytes :=
  go input.toList []
where
  go : List Char → Bytes → Except String Bytes
  | [], bytes => pure bytes.reverse
  | high :: low :: rest, bytes => do
    let high ← hexDigit high
    let low ← hexDigit low
    go rest ((16 * high + low).toUInt8 :: bytes)
  | _, _ => throw "odd hexadecimal string length"

private def toHex (bytes : Bytes) : String :=
  let digit := fun n : Nat ↦ Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.flatMap fun x ↦ [digit (x.toNat / 16), digit (x.toNat % 16)])

private def bytes (request : Json) (name : String) : Except String Bytes := do
  fromHex (← request.getObjValAs? String name)

private def profile (request : Json) : Except String Profile := do
  match ← request.getObjValAs? String "profile" with
  | "standard" => pure .standard
  | "automated" => pure .automated
  | _ => throw "unknown profile"

private structure Keys where
  entries : Array SecretKey := #[]

private def request (ops : Operations) (keys : Keys) (line : String) : Except String (Json × Keys) := do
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
  | "prepare" =>
    let seed ← bytes input "seed"
    unless seed.length = 32 do throw "expected a 32-byte seed"
    let p ← profile input
    let (pk, key) := Id.run (Gen.keygen ops.hashes seed p.b)
    let result := Json.mkObj [("pk", toJson (toHex pk)), ("key", toJson keys.entries.size)]
    pure (result, ⟨keys.entries.push key⟩)
  | "sign" =>
    let keyId ← input.getObjValAs? Nat "key"
    let some key := keys.entries[keyId]? | throw "unknown key"
    let message ← bytes input "message"
    pure (toJson ((Id.run (Gen.sign ops.hashes key message)).map toHex), keys)
  | _ => throw "unknown operation"

/-- One response per input line. Prepared keys belong to this process. -/
def run (ops : Operations) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut keys : Keys := {}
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
