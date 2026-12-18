#!/usr/bin/env python3
"""Generate a worked example with the compiled reference runner."""

import argparse
import json
from pathlib import Path
import sys

from check_runners import BIN, FORMAL
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession

sys.path.insert(0, str(FORMAL.parent / "evm"))
from sphincs import A, K, LAYERS, MSG_LEN, N, SIG, V


CODE = chr(96)


def block(lines, name, value):
    lines.extend(["", f"**{name}**", "", CODE*3 + "text", value, CODE*3])


def words(data):
    return "\n".join(data[i:i+N].hex() for i in range(0, len(data), N))


def render(seed, message, pk, signature, kdf_input, material, trace):
    P, root = pk[:N], pk[N:]
    lines = [
        "# Worked leanSPHINCS example", "",
        "This example uses a public test seed and the standard profile. The compiled reference",
        "generated the key and signature. Its verification trace supplies the hash inputs and",
        "outputs shown below. The seed and derived PRF key are for this example alone.", "",
        f"Regenerate with {CODE}python3 scripts/worked_example.py{CODE} from the formal directory.",
        "Pass --trace-output FILE for every individual verification hash input and output.", "",
        "## Prepare",
    ]
    block(lines, "Seed", seed.hex())
    block(lines, "SHAKE256 input for key derivation", kdf_input.hex())
    block(lines, "Public seed P", P.hex())
    block(lines, "Randomizer PRF key", material[N:].hex())
    block(lines, "Published root", root.hex())
    block(lines, "Public key P ‖ root", pk.hex())

    lines.extend(["", "## Sign and recover", "",
                  f"The signature concatenates the randomizer, {K} FORS openings, and three",
                  "WOTS signatures with their authentication paths, in bottom-to-top order."])
    block(lines, "Message", message.hex())
    block(lines, "Randomizer", signature[:N].hex())
    calls = [(bytes.fromhex(c["input"]), bytes.fromhex(c["output"])) for c in trace["calls"]]
    block(lines, "Message digest input", calls[0][0].hex())
    block(lines, "Message digest", calls[0][1].hex())
    digest = calls[0][1]
    md = (K * A + 7) // 8
    hypertree_index = (int.from_bytes(digest[md:md+4], "big") % (1 << 25) << 5) | (digest[md+4] & 31)
    fors_indices = [int.from_bytes(digest[:md], "big") >> (8 * md - A * (i+1)) & ((1 << A) - 1) for i in range(K)]
    lines.extend(["", f"Hypertree index {hypertree_index}. FORS indices",
                  f"{', '.join(map(str, fors_indices))}."])

    offset = N
    for i, index in enumerate(fors_indices):
        values = words(signature[offset:offset+(A+1)*N]).splitlines()
        block(lines, f"FORS opening {i} for index {index}", "\n".join(
            [f"secret  {values[0]}"] + [f"path[{j}] {value}" for j, value in enumerate(values[1:])]))
        offset += (A+1)*N
    tagged = calls[1:]
    (fors_input, fors_hash), = [(data, out) for data, out in tagged if data[N+9] == 4]
    block(lines, "FORS roots in order", words(fors_input[N+22:]))
    block(lines, "Recovered FORS public key", fors_hash[:N].hex())

    for layer, height in enumerate(LAYERS):
        lines.extend(["", f"### Hypertree layer {layer}"])
        layer_calls = [(data, out) for data, out in tagged if data[N] == layer]
        (digit_input, digit_digest), = [(data, out) for data, out in layer_calls if data[N+9] == 7]
        (wots_input, wots_digest), = [(data, out) for data, out in layer_calls if data[N+9] == 1]
        climb = [out for data, out in layer_calls if data[N+9] == 2]
        counter, offset = signature[offset:offset+4], offset+4
        if counter != digit_input[-4:] or len(climb) != height:
            raise ValueError(f"signature or trace layout changed at layer {layer}")
        block(lines, f"Counter {int.from_bytes(counter, 'big')} in big-endian bytes", counter.hex())
        block(lines, f"WOTS digit digest and first {V} nibbles", f"{digit_digest.hex()}\n{digit_digest.hex()[:V]}")
        block(lines, "Chain values in the signature", words(signature[offset:offset+V*N]))
        block(lines, "Chain ends recovered for WOTS compression", words(wots_input[N+22:]))
        block(lines, "Recovered WOTS public key", wots_digest[:N].hex())
        offset += V*N
        block(lines, "Authentication path", words(signature[offset:offset+height*N]))
        block(lines, "Parents recovered along the path", "\n".join(out[:N].hex() for out in climb))
        offset += height*N

    if offset != len(signature) or len(signature) != SIG or climb[-1][:N] != root or not trace["valid"]:
        raise ValueError("the reference did not verify the reconstructed example")
    lines.extend(["", "## Verify", "",
                  f"The reference used {trace['hashes']} Keccak-256 calls. The last recovered",
                  f"root equals the published root {CODE}{root.hex()}{CODE}, so verification returns true.", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=FORMAL / "WorkedExample.md")
    parser.add_argument("--trace-output", type=Path)
    parser.add_argument("--check", action="store_true", help="compare with the checked-in guide")
    args = parser.parse_args()
    seed, message = bytes(range(32)), bytes(range(MSG_LEN))
    kdf_input = b"leanSPHINCS" + bytes(8) + b"\x0a" + bytes(9) + b"\x09" + bytes(12) + seed
    with RunnerSession(BIN / "ref") as ref:
        key = ref.request(dict(op="prepare", seed=seed.hex(), profile="standard"))
        material = bytes.fromhex(ref.request(dict(op="shake", data=kdf_input.hex(), size=N+32)))
        pk = bytes.fromhex(key["pk"])
        if material[:N] != pk[:N]:
            raise ValueError("key derivation encoding differs from the reference")
        signature = ref.request(dict(op="sign", key=key["key"], message=message.hex()))
        if signature is None:
            raise ValueError("the reference signer exhausted a search")
        trace = ref.request(dict(op="verifyTrace", pk=pk.hex(), message=message.hex(), signature=signature, full=True))
    guide = render(seed, message, pk, bytes.fromhex(signature), kdf_input, material, trace)
    if args.check:
        if guide != args.output.read_text(encoding="utf-8"):
            raise SystemExit(f"{args.output} differs from the reference runner")
    else:
        args.output.write_text(guide, encoding="utf-8")
    if args.trace_output:
        args.trace_output.write_text(json.dumps(trace, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
