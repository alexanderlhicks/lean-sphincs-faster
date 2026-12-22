#!/usr/bin/env python3
"""Compare key generation and signing across implementations on seeded random keys and messages.

Every implementation must return the same public key for each seed and the same signature bytes (or the same
refusal) for each message. Each fresh signature is then verified by every verifier, so the campaign also
supplies valid signatures at new leaves for `fuzz_verify.py --extra-corpus`.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
import ctypes
import json
from pathlib import Path
import random
import sys

from check_runners import BIN, FORMAL
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession  # noqa: E402

from pysphincs import sphincs  # noqa: E402  (sphincs.py with pycryptodome's and hashlib's sponges)


PROFILES = {"standard": sphincs.STANDARD, "automated": sphincs.AUTOMATED}


class Buffer(ctypes.Structure):
    _fields_ = [("data", ctypes.POINTER(ctypes.c_uint8)), ("len", ctypes.c_size_t)]


class LeanVM:
    """leanVM bindings 0.25.0. Its 32-byte-seed key is the standard profile's."""

    def __init__(self, library):
        self.lib = ctypes.CDLL(str(Path(library).resolve()))
        self.lib.lpq_sphincs_verify.argtypes = [ctypes.c_char_p, ctypes.c_size_t] * 3
        self.lib.lpq_sphincs_verify.restype = ctypes.c_int32

    def _take(self, buffer):
        data = bytes(ctypes.cast(buffer.data, ctypes.POINTER(ctypes.c_uint8 * buffer.len)).contents) if buffer.len else b""
        self.lib.lpq_buffer_free(buffer.data, ctypes.c_size_t(buffer.len))
        return data

    def keygen(self, seed):
        key = ctypes.c_void_p()
        if self.lib.lpq_sphincs_secret_key_from_seed(seed, ctypes.c_size_t(len(seed)), ctypes.byref(key)) != 0:
            raise RuntimeError("leanVM rejected a 32-byte seed")
        out = Buffer()
        if self.lib.lpq_sphincs_secret_key_public_key(key, ctypes.byref(out)) != 0:
            raise RuntimeError("leanVM returned no public key")
        return key, self._take(out)

    def sign(self, key, message):
        out = Buffer()
        status = self.lib.lpq_sphincs_secret_key_sign(key, message, ctypes.c_size_t(len(message)), ctypes.byref(out))
        if status == 1:
            return None  # a checked refusal; 2 is a caught Rust panic, which must not pass as one
        if status != 0:
            raise RuntimeError(f"leanVM returned an unexpected status {status}")
        return self._take(out)

    def destroy(self, key):
        self.lib.lpq_sphincs_secret_key_destroy(key)

    def verify(self, pk, message, signature):
        status = self.lib.lpq_sphincs_verify(pk, len(pk), message, len(message), signature, len(signature))
        if status not in (0, 1):
            raise RuntimeError(f"leanVM returned an unexpected status {status}")
        return status == 0


def python_sign(sk, message):
    if len(message) != sphincs.MSG_LEN:
        return None  # sphincs.py asserts the length; the specification returns `none`
    return sphincs.sign(sk, message)


def campaign(seed, keys, messages, automated_keys):
    """The jobs: one per key, with its profile, its seed and its messages (some of the wrong length)."""
    rng = random.Random(seed)
    edge_seeds = [bytes(32), bytes([0xFF]) * 32]
    jobs = []
    for k in range(keys + automated_keys):
        profile = "standard" if k < keys else "automated"
        key_seed = edge_seeds[k] if k < min(keys, len(edge_seeds)) else rng.randbytes(32)
        batch = [bytes(sphincs.MSG_LEN), bytes([0xFF]) * sphincs.MSG_LEN] if k == 0 else []
        batch += [rng.randbytes(sphincs.MSG_LEN) for _ in range(messages - len(batch))]
        if k == 0:
            batch += [rng.randbytes(sphincs.MSG_LEN - 1), rng.randbytes(sphincs.MSG_LEN + 1), b""]
        jobs.append(dict(index=k, profile=profile, seed=key_seed, messages=batch))
    return jobs


def run_job(job, library, reference_messages, fast_runner="fast", fast_args=()):
    """Key generation and signing for one key in every implementation, then every verifier on each result."""
    profile, key_seed = job["profile"], job["seed"]
    leanvm = LeanVM(library) if library else None
    rows, comparisons = [], {}

    def count(name):
        comparisons[name] = comparisons.get(name, 0) + 1

    with RunnerSession(BIN / fast_runner, *fast_args) as fast:
        prepared = fast.request({"op": "prepare", "seed": key_seed.hex(), "profile": profile})
        pk = {"fast": prepared["pk"]}
        fast_signatures = [fast.request({"op": "sign", "key": prepared["key"], "message": m.hex()})
                           for m in job["messages"]]
    signatures = [{"fast": s} for s in fast_signatures]

    # Python key generation of the automated profile hashes 2^20 one-time keys: it takes hours on one core.
    if profile == "standard":
        python_pk, python_sk = sphincs.keygen(key_seed, PROFILES[profile])
        pk["python"] = python_pk.hex()
        for m, outputs in zip(job["messages"], signatures, strict=True):
            sig = python_sign(python_sk, m)
            outputs["python"] = sig.hex() if sig is not None else None

    if leanvm is not None and profile == "standard":
        key, leanvm_pk = leanvm.keygen(key_seed)
        try:
            pk["leanVM"] = leanvm_pk.hex()
            for m, outputs in zip(job["messages"], signatures, strict=True):
                sig = leanvm.sign(key, m)
                outputs["leanVM"] = sig.hex() if sig is not None else None
        finally:
            leanvm.destroy(key)

    if reference_messages:
        with RunnerSession(BIN / "ref") as ref:
            prepared = ref.request({"op": "prepare", "seed": key_seed.hex(), "profile": profile})
            pk["reference"] = prepared["pk"]
            for m, outputs in list(zip(job["messages"], signatures, strict=True))[:reference_messages]:
                outputs["reference"] = ref.request({"op": "sign", "key": prepared["key"], "message": m.hex()})

    for name in pk:
        count(f"keygen/{name}")
    expected_pk = pk["fast"]
    keygen_mismatch = any(value != expected_pk for value in pk.values())
    if keygen_mismatch:
        rows.append(dict(kind="keygen", profile=profile, seed=key_seed.hex(), actual=pk))

    valid = []
    with RunnerSession(BIN / fast_runner) as fast, RunnerSession(BIN / "ref") as ref:
        for m, outputs in zip(job["messages"], signatures, strict=True):
            for name in outputs:
                count(f"sign/{name}")
            if any(value != outputs["fast"] for value in outputs.values()):
                rows.append(dict(kind="sign", profile=profile, seed=key_seed.hex(), message=m.hex(), actual=outputs))
            sig = outputs["fast"]
            if sig is None:
                if len(m) == sphincs.MSG_LEN:
                    rows.append(dict(kind="refusal", profile=profile, seed=key_seed.hex(), message=m.hex(),
                                     actual=outputs))
                continue
            request = {"op": "verify", "pk": expected_pk, "message": m.hex(), "signature": sig}
            raw = (bytes.fromhex(expected_pk), m, bytes.fromhex(sig))
            verdicts = {"fast": fast.request(request), "reference": ref.request(request),
                        "python": sphincs.verify(*raw)}
            if leanvm is not None:
                verdicts["leanVM"] = leanvm.verify(*raw)
            for name in verdicts:
                count(f"verify/{name}")
            if not all(verdicts.values()):
                rows.append(dict(kind="verify", profile=profile, seed=key_seed.hex(), message=m.hex(),
                                 actual=verdicts))
            valid.append(dict(request=request, expected=True, profile=profile))
    return dict(index=job["index"], rows=rows, comparisons=comparisons, valid=valid)


def replay_jobs(path):
    jobs = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        job = jobs.setdefault((row["profile"], row["seed"]),
                              dict(index=len(jobs), profile=row["profile"], seed=bytes.fromhex(row["seed"]), messages=[]))
        if "message" in row:
            job["messages"].append(bytes.fromhex(row["message"]))
    return list(jobs.values())


def write_report(path, args, totals, signatures, mismatches):
    lines = [
        "# Key generation and signing campaign", "",
        f"Parameters: {sphincs.N}-byte nodes, {sphincs.MSG_LEN}-byte messages, {sphincs.SIG}-byte signatures; "
        f"leanVM bindings 0.25.0 {'compared' if args.leanvm else 'not loaded'}" + ("; fast runner with --parallel" if args.parallel else "") + ".", "",
        f"Seed {args.seed}: standard-profile keys: {args.keys}; automated-profile keys: {args.automated_keys};",
        f"{args.messages} messages per key ({signatures} signing requests, including wrong-length messages).",
        "A `keygen` or `sign` row counts the public keys or signatures (or refusals) that had to equal fast Lean's.",
        "A `verify` row counts the fresh signatures that verifier had to accept. A mismatch fails the campaign.", "",
        "| Comparison | Count |", "| --- | ---: |",
    ]
    lines += [f"| {name} | {count} |" for name, count in sorted(totals.items())]
    lines += ["", f"Mismatches: {mismatches}."]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=829)
    parser.add_argument("--keys", type=int, default=4, help="standard-profile keys (the first two seeds are 00…00 and ff…ff)")
    parser.add_argument("--automated-keys", type=int, default=0,
                        help="automated-profile keys: fast Lean signs, and every verifier checks the signatures")
    parser.add_argument("--messages", type=int, default=8, help="messages of the right length per key")
    parser.add_argument("--reference-messages", type=int, default=0,
                        help="also generate each key and sign this many messages with the native reference runner")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--fast-runner", choices=["fast", "fast-native"], default="fast",
                        help="fast executable to compare; fast-native comes from python3 -m hashsig_tools.native")
    parser.add_argument("--parallel", action="store_true",
                        help="prepare and sign with the fast runner's --parallel (Fast.signParallel)")
    parser.add_argument("--leanvm", type=Path, help="shared library linked from leanVM bindings 0.25.0")
    parser.add_argument("--replay", type=Path, help="rerun the keys and messages of saved mismatches")
    parser.add_argument("--mismatches", type=Path, default=FORMAL / ".lake/sign-mismatches.jsonl")
    parser.add_argument("--emit-valid", type=Path, help="write the fresh valid signatures as a verification corpus")
    parser.add_argument("--report", type=Path, help="write the comparison counts as Markdown")
    args = parser.parse_args()
    if args.keys < 0 or args.automated_keys < 0 or args.messages < 2 or args.workers < 1:
        parser.error("--keys and --automated-keys must be nonnegative, --messages at least 2, --workers positive")
    if args.replay and args.replay.resolve() == args.mismatches.resolve():
        parser.error("use a separate --mismatches file for replay")

    jobs = replay_jobs(args.replay) if args.replay else campaign(args.seed, args.keys, args.messages, args.automated_keys)
    if not jobs:
        parser.error("no keys to compare")
    totals, valid, failures = {}, [], 0
    args.mismatches.parent.mkdir(parents=True, exist_ok=True)
    with args.mismatches.open("a", encoding="utf-8", buffering=1) as log, \
            ProcessPoolExecutor(max_workers=args.workers) as pool:
        futures = [pool.submit(run_job, job, args.leanvm, args.reference_messages if job["index"] == 0 else 0,
                              args.fast_runner, ("--parallel",) if args.parallel else ())
                   for job in jobs]
        for future in futures:
            result = future.result()
            for name, count in result["comparisons"].items():
                totals[name] = totals.get(name, 0) + count
            for row in result["rows"]:
                failures += 1
                log.write(json.dumps({**row, "campaign_seed": args.seed}) + "\n")
            valid += result["valid"]
    if args.emit_valid:
        args.emit_valid.parent.mkdir(parents=True, exist_ok=True)
        args.emit_valid.write_text("".join(json.dumps(row) + "\n" for row in valid), encoding="utf-8")
    signatures = sum(len(job["messages"]) for job in jobs)
    if args.report:
        write_report(args.report, args, totals, signatures, failures)
    print(json.dumps({"seed": args.seed, "keys": len(jobs), "signing_requests": signatures,
                      "valid_signatures": len(valid), "comparisons": dict(sorted(totals.items())),
                      "mismatches": failures}, indent=2))
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")


if __name__ == "__main__":
    main()
