#!/usr/bin/env python3
"""Replay the same byte-level requests in both native runners and report cold process costs."""

import argparse
import json
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time


FORMAL = Path(__file__).resolve().parents[1]
BIN = FORMAL / ".lake" / "build" / "bin"


def smoke_cases():
    return [
        ({"op": "keccak", "data": ""}, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
        ({"op": "shake", "data": "", "size": 0}, ""),
        ({"op": "shake", "data": "", "size": 32}, "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"),
        ({"op": "verify", "pk": "", "message": "", "signature": ""}, False),
    ]


def corpus_cases(cases_path: Path, expected_path: Path):
    cases = []
    for case, expected in zip(cases_path.read_text().splitlines(), expected_path.read_text().splitlines(), strict=True):
        op, *fields = case.split("\t")
        result = expected.rsplit(" ", 1)[0]
        if op == "keccak":
            (data,) = fields
            request = {"op": op, "data": data}
        elif op == "shake":
            data, size = fields
            request = {"op": op, "data": data, "size": int(size)}
        elif op == "verify":
            pk, message, signature = fields
            request = {"op": op, "pk": pk, "message": message, "signature": signature}
            result = json.loads(result)
        else:
            raise ValueError(f"unknown corpus operation {op}")
        cases.append((request, result))
    return cases


def standard_signing_cases(cases):
    """Regenerate the standard-profile Python vector from Tests/Spec.lean."""
    seed = bytes(range(0x80, 0xa0)).hex()
    message = bytes(range(0xa0, 0xc8)).hex()
    pk = "4b63438300850703518aa350eae47e8f786ec3f6759fa3bee2fadfab29a18c6a067d5ec9a48c4e48"
    for request, expected in cases:
        if (expected is True and request["op"] == "verify" and request["pk"] == pk
                and request["message"] == message):
            return [
                ({"op": "prepare", "profile": "standard", "seed": seed}, {"pk": pk, "key": 0}),
                ({"op": "sign", "key": 0, "message": message}, request["signature"]),
            ]
    raise ValueError("the corpus is missing the standard signing vector from Tests/Spec.lean")


def python_verification_cases(cases, mutations, seed):
    from pysphincs import sphincs

    requests = [request for request, _ in cases if request["op"] == "verify"]
    valid = [request for request, expected in cases if request["op"] == "verify" and expected is True]
    if not valid:
        raise ValueError("a corpus with at least one valid signature is required for mutations")
    rng = random.Random(seed)
    fields = ("pk", "message", "signature")
    for idx in range(mutations):
        request = valid[idx % len(valid)].copy()
        field = rng.choice(fields)
        data = bytearray.fromhex(request[field])
        index = rng.randrange(len(data))
        data[index] ^= 1 << rng.randrange(8)
        request[field] = data.hex()
        requests.append(request)
    return [(request, sphincs.verify(*(bytes.fromhex(request[field]) for field in fields)))
            for request in requests]


def check(runner: Path, cases, max_rss_mib, max_startup_ms, *flags):
    label = " ".join((runner.name, *flags))
    payload = "".join(json.dumps(request) + "\n" for request, _ in cases)
    started = time.monotonic()
    run = subprocess.run(
        ["/usr/bin/time", "-f", "%M", str(runner), *flags],
        input=payload, text=True, capture_output=True, check=True,
    )
    elapsed = time.monotonic() - started
    responses = [json.loads(line) for line in run.stdout.splitlines()]
    for idx, (response, (_, expected)) in enumerate(zip(responses, cases, strict=True), start=1):
        if response != {"ok": expected}:
            raise ValueError(f"{label}: mismatch on case {idx}: {response!r}")
    startup_ms = []
    for _ in range(5):
        start = time.perf_counter_ns()
        subprocess.run([runner, *flags], input=b"", check=True, stdout=subprocess.DEVNULL)
        startup_ms.append((time.perf_counter_ns() - start) / 1e6)
    rss_kib = int(run.stderr.strip())
    median_ms = statistics.median(startup_ms)
    print(f"{label}: {len(cases)} matches in {elapsed:.2f} s, peak corpus RSS {rss_kib} KiB, "
          f"median fresh process startup {median_ms:.2f} ms")
    if max_rss_mib is not None and rss_kib > max_rss_mib * 1024:
        raise ValueError(f"{label}: peak RSS exceeded {max_rss_mib} MiB")
    if max_startup_ms is not None and median_ms > max_startup_ms:
        raise ValueError(f"{label}: median startup exceeded {max_startup_ms} ms")
    return [(request, response["ok"]) for (request, _), response in zip(cases, responses, strict=True)]


class SolidityMismatch(RuntimeError):
    def __init__(self, index):
        super().__init__(f"Solidity disagreed on case {index}")
        self.index = index


def check_solidity(cases, quiet=False):
    if not cases:
        return
    evm = FORMAL.parent / "evm"
    with tempfile.TemporaryDirectory(prefix="leansphincs-solidity-") as stage:
        root = Path(stage)
        for folder in ("src", "test", "cache"):
            (root / folder).mkdir()
        shutil.copyfile(evm / "foundry.toml", root / "foundry.toml")
        shutil.copyfile(evm / "src/ILeanSphincs.sol", root / "src/ILeanSphincs.sol")
        shutil.copyfile(FORMAL / "scripts/RunnerDifferential.t.sol", root / "test/RunnerDifferential.t.sol")
        initcode = bytes.fromhex((evm / "bytecode/leansphincs_initcode.hex").read_text().strip().removeprefix("0x"))
        (root / "cache/initcode.bin").write_bytes(initcode)
        toml = root / "foundry.toml"
        toml.write_text(toml.read_text().replace('path = "./bytecode"', 'path = "./cache"'))
        count = 0
        with (root / "cache/differential.bin").open("wb") as stream:
            for request, result in cases:
                if request["op"] != "verify":
                    continue
                pk, message, signature = (bytes.fromhex(request[field]) for field in ("pk", "message", "signature"))
                stream.write(int(result).to_bytes(32, "big") + len(pk).to_bytes(32, "big") +
                             len(message).to_bytes(32, "big") + len(signature).to_bytes(32, "big"))
                stream.write(pk + message + signature)
                count += 1
        if not quiet:
            print(f"EVM verifier (evm/bytecode) differential verification on {count} cases", flush=True)
        run = subprocess.run(["forge", "test", "--offline", "--color", "never"], cwd=root,
                             capture_output=True, text=True)
        if not quiet or run.returncode:
            print(run.stdout, end="", flush=True)
            print(run.stderr, end="", file=sys.stderr, flush=True)
        if run.returncode:
            match = re.search(r"Disagreement\((\d+)\)", run.stdout + run.stderr)
            if match:
                raise SolidityMismatch(int(match.group(1)))
            run.check_returncode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, help="JSON-lines file of requests and expected responses")
    parser.add_argument("--runner", choices=["fast", "fast-native"], default="fast",
                        help="which optimized executable to check")
    parser.add_argument("--fast-only", action="store_true", help="skip the reference runner")
    parser.add_argument("--standard-signing", action="store_true",
                        help="also reproduce the standard signing vector serially and with --parallel, "
                             "and replay the corpus with --parallel")
    parser.add_argument("--cases", type=Path)
    parser.add_argument("--expected", type=Path)
    parser.add_argument("--max-rss-mib", type=float)
    parser.add_argument("--max-startup-ms", type=float)
    parser.add_argument("--python-mutations", type=int, default=0,
                        help="compare Fast Lean with sphincs.py, adding this many seeded bit mutations")
    parser.add_argument("--seed", type=int, default=829, help="seed for bit mutations")
    parser.add_argument("--solidity", action="store_true", help="compare Fast Lean with the assembled EVM verifier (evm/bytecode)")
    args = parser.parse_args()
    if (args.cases is None) != (args.expected is None):
        parser.error("--cases and --expected must be supplied together")
    if args.corpus is not None and args.cases is not None:
        parser.error("--corpus and --cases are alternative input formats")
    if args.python_mutations < 0:
        parser.error("--python-mutations must be nonnegative")
    if args.corpus is not None:
        entries = [json.loads(line) for line in args.corpus.read_text().splitlines()]
        cases = [(entry["request"], entry["expected"]) for entry in entries]
    elif args.cases is not None:
        cases = corpus_cases(args.cases, args.expected)
    else:
        cases = smoke_cases()
    if not args.fast_only:
        check(BIN / "ref", cases, args.max_rss_mib, args.max_startup_ms)
    fast_cases = check(BIN / args.runner, cases, args.max_rss_mib, args.max_startup_ms)
    if args.standard_signing:
        signing = standard_signing_cases(cases)
        for flags in [(), ("--parallel",)]:
            check(BIN / args.runner, signing, args.max_rss_mib, args.max_startup_ms, *flags)
        check(BIN / args.runner, cases, args.max_rss_mib, args.max_startup_ms, "--parallel")
    if args.python_mutations:
        differential = python_verification_cases(cases, args.python_mutations, args.seed)
        print(f"sphincs.py differential verification with {args.python_mutations} mutations and seed {args.seed}")
        fast_cases = check(BIN / args.runner, differential, args.max_rss_mib, args.max_startup_ms)
    if args.solidity:
        check_solidity(fast_cases)


if __name__ == "__main__":
    main()
