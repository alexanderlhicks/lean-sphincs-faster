import Runner.Protocol

namespace leanSphincs.Runner.Reference

open Lean Spec

private structure HashCall where
  input : Bytes
  output : Bytes

/-- Only the summary state is needed for coverage. Full traces retain the same calls for fixtures. -/
private structure Trace where
  calls : Array HashCall := #[]
  lastInput : Bytes := []
  hashes : Nat := 0

private def tracingHashes (full : Bool) : Hashes (StateM Trace) :=
  ⟨fun input => do
    let output := Id.run (concreteHashes.keccak256 input)
    modify fun trace => ⟨if full then trace.calls.push ⟨input, output⟩ else trace.calls, input, trace.hashes + 1⟩
    return output,
   fun input size => pure (Id.run (concreteHashes.shake256 input size))⟩

private def rejection (pk message signature : Bytes) (valid : Bool) (trace : Trace) : String :=
  if valid then "accept"
  else if pk.length ≠ 2 * N then "pkLength"
  else if message.length ≠ MSG_LEN then "messageLength"
  else if signature.length ≠ SIG then "signatureLength"
  else if trace.lastInput.length = 2 * N + 22 + 4 &&
      (trace.lastInput.getD (N + 9) 0).toNat = ENCODING then
    "digits" ++ toString (trace.lastInput.getD N 0).toNat
  else if trace.lastInput.length = 3 * N + 22 &&
      (trace.lastInput.getD N 0).toNat = LAYERS.length - 1 &&
      (trace.lastInput.getD (N + 9) 0).toNat = TREE &&
      toNat ((trace.lastInput.drop (N + 14)).take 4) = LAYERS.getLastD 0 then "root"
  else "unclassified"

def verifyTrace (pk message signature : Bytes) (full : Bool) : Json :=
  let (valid, trace) := (Gen.verify (tracingHashes full) pk message signature).run {}
  let fields := [("valid", toJson valid), ("branch", toJson (rejection pk message signature valid trace)),
    ("hashes", toJson trace.hashes)]
  let calls := trace.calls.map fun call =>
    Json.mkObj [("input", toJson (toHex call.input)), ("output", toJson (toHex call.output))]
  Json.mkObj (if full then fields ++ [("calls", .arr calls)] else fields)

end leanSphincs.Runner.Reference
