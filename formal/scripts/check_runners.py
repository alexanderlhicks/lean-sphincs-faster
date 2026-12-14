#!/usr/bin/env python3
"""Replay the same byte-level requests in both native runners and report cold process costs."""

import argparse
import json
from pathlib import Path
import statistics
import subprocess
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


def check(runner: Path, cases):
    payload = "".join(json.dumps(request) + "\n" for request, _ in cases)
    run = subprocess.run(
        ["/usr/bin/time", "-f", "%M", str(runner)],
        input=payload, text=True, capture_output=True, check=True,
    )
    responses = [json.loads(line) for line in run.stdout.splitlines()]
    for idx, (response, (_, expected)) in enumerate(zip(responses, cases, strict=True), start=1):
        if response != {"ok": expected}:
            raise ValueError(f"{runner.name}: mismatch on case {idx}: {response!r}")
    startup_ms = []
    for _ in range(5):
        start = time.perf_counter_ns()
        subprocess.run([runner], input=b"", check=True, stdout=subprocess.DEVNULL)
        startup_ms.append((time.perf_counter_ns() - start) / 1e6)
    print(
        f"{runner.name}: {len(cases)} matches, peak corpus RSS {run.stderr.strip()} KiB, "
        f"median fresh process startup {statistics.median(startup_ms):.2f} ms"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path)
    parser.add_argument("--expected", type=Path)
    args = parser.parse_args()
    if (args.cases is None) != (args.expected is None):
        parser.error("--cases and --expected must be supplied together")
    cases = smoke_cases() if args.cases is None else corpus_cases(args.cases, args.expected)
    for name in ("ref", "fast"):
        check(BIN / name, cases)


if __name__ == "__main__":
    main()
