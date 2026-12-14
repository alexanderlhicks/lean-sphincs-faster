#!/usr/bin/env python3
"""Exercise verifier branches with seeded mutations of valid signatures."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes
import json
from pathlib import Path
import random
import sys

from check_runners import BIN, FORMAL, SolidityMismatch, check_solidity
from runner_session import RunnerSession

sys.path.insert(0, str(FORMAL.parent / "evm"))
from gen import A, K, LAYERS, N, V, sphincs


FIELDS = ("pk", "message", "signature")
BRANCHES = {"accept", "pkLength", "messageLength", "signatureLength", "digits0", "digits1", "digits2", "root"}


def regions():
    ranges = [
        ("pkLength", "pk", None, None),
        ("messageLength", "message", None, None),
        ("signatureLength", "signature", None, None),
        ("pkSeed", "pk", 0, N),
        ("pkRoot", "pk", N, 2 * N),
        ("message", "message", 0, sphincs.MSG_LEN),
        ("randomizer", "signature", 0, N),
    ]
    offset = N
    for _ in range(K):
        ranges.extend([
            ("forsSecret", "signature", offset, offset + N),
            ("forsPath", "signature", offset + N, offset + (A+1) * N),
        ])
        offset += (A+1) * N
    for layer, height in enumerate(LAYERS):
        path = offset + 4 + V * N
        ranges.extend([
            (f"counter{layer}", "signature", offset, offset + 4),
            (f"chain{layer}", "signature", offset + 4, path),
            (f"path{layer}", "signature", path, path + height * N),
        ])
        offset = path + height * N
    assert offset == sphincs.SIG
    return ranges


def mutations(corpus, rng, count):
    bases = [row["request"] for row in corpus if row["request"]["op"] == "verify" and row["expected"] is True]
    if not bases:
        raise ValueError("the corpus needs a valid signature")
    for base in bases:
        yield "valid", base
    by_kind = {}
    for kind, field, lo, hi in regions():
        by_kind.setdefault(kind, []).append((field, lo, hi))
    kinds = list(by_kind)
    for i in range(count):
        if i % len(kinds) == 0:
            rng.shuffle(kinds)
        kind = kinds[i % len(kinds)]
        field, lo, hi = rng.choice(by_kind[kind])
        request = rng.choice(bases).copy()
        data = bytearray.fromhex(request[field])
        if lo is None:
            if rng.randrange(2):
                at = rng.randrange(len(data))
                del data[at:at + rng.randint(1, 4)]
            else:
                at = rng.randrange(len(data) + 1)
                data[at:at] = rng.randbytes(rng.randint(1, 4))
        else:
            data[rng.randrange(lo, hi)] ^= rng.randrange(1, 256)
        request[field] = data.hex()
        yield kind, request


def native_verifier(library):
    verify = ctypes.CDLL(str(library.resolve())).lpq_sphincs_verify
    verify.argtypes = [ctypes.c_char_p, ctypes.c_size_t] * 3
    verify.restype = ctypes.c_int32

    def accepts(pk, message, signature):
        result = verify(pk, len(pk), message, len(message), signature, len(signature))
        if result not in (0, 1):
            raise RuntimeError(f"leanVM returned an unexpected status {result}")
        return result == 0

    return accepts


def execute(batch, library):
    leanvm = native_verifier(library) if library else None
    with RunnerSession(BIN / "ref") as ref, RunnerSession(BIN / "fast") as fast:
        results = []
        for kind, request in batch:
            trace = ref.request({**request, "op": "verifyTrace"})
            raw = [bytes.fromhex(request[field]) for field in FIELDS]
            result = {"fast": fast.request(request), "python": sphincs.verify(*raw)}
            if leanvm is not None:
                result["leanVM"] = leanvm(*raw)
            results.append((kind, request, trace, result))
    return results


def batches(cases, size):
    return [cases[i:i + size] for i in range(0, len(cases), size)]


def solidity_disagreements(cases):
    try:
        check_solidity([(row["request"], row["expected"]) for row in cases], quiet=True)
    except SolidityMismatch as failure:
        yield {**cases[failure.index], "actual": {"solidity": not cases[failure.index]["expected"]}}
        yield from solidity_disagreements(cases[:failure.index] + cases[failure.index + 1:])


def replay_cases(path):
    for line in path.read_text().splitlines():
        row = json.loads(line)
        if row["request"]["op"] == "verify":
            yield row.get("mutation", "replay"), row["request"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, default=FORMAL / "Tests/RunnerCorpus.jsonl")
    parser.add_argument("--replay", type=Path, help="re-evaluate saved requests in every selected verifier")
    parser.add_argument("--seed", type=int, default=829)
    parser.add_argument("--mutations", type=int, default=4096)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--mismatches", type=Path, default=FORMAL / ".lake/verify-mismatches.jsonl")
    parser.add_argument("--leanvm", type=Path, help="shared library linked from leanVM bindings 0.23.0")
    parser.add_argument("--solidity", action="store_true")
    args = parser.parse_args()
    if args.replay and args.replay.resolve() == args.mismatches.resolve():
        parser.error("use a separate --mismatches file for replay")
    if args.mutations < 0 or args.workers < 1:
        parser.error("--mutations must be nonnegative and --workers must be positive")
    if args.replay:
        cases = list(replay_cases(args.replay))
    else:
        corpus = [json.loads(line) for line in args.corpus.read_text().splitlines()]
        cases = list(mutations(corpus, random.Random(args.seed), args.mutations))
    if not cases:
        parser.error("no verification cases")
    args.mismatches.parent.mkdir(parents=True, exist_ok=True)
    branches, by_kind, comparisons = Counter(), Counter(), Counter()
    evm_cases = []
    failures = 0

    with args.mismatches.open("a", encoding="utf-8", buffering=1) as log:
        def save(row):
            nonlocal failures
            failures += 1
            log.write(json.dumps(row) + "\n")

        jobs = batches(cases, 48)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for batch in pool.map(execute, jobs, [args.leanvm] * len(jobs)):
                for kind, request, trace, answers in batch:
                    expected, branch = trace["valid"], trace["branch"]
                    branches[branch] += 1
                    by_kind[kind, branch] += 1
                    comparisons.update(answers.keys())
                    row = dict(request=request, expected=expected, seed=args.seed, mutation=kind, branch=branch)
                    if any(answer != expected for answer in answers.values()):
                        save({**row, "actual": answers})
                    if args.solidity and len(request["pk"]) == 4*N and len(request["message"]) == 2*sphincs.MSG_LEN:
                        evm_cases.append(row)
        for batch in batches(evm_cases, 512):
            comparisons["solidity"] += len(batch)
            for row in solidity_disagreements(batch):
                save(row)

    print(json.dumps({
        "seed": args.seed, "cases": len(cases), "branches": dict(sorted(branches.items())),
        "mutation_branches": {f"{kind}/{branch}": count for (kind, branch), count in sorted(by_kind.items())},
        "comparisons": dict(sorted(comparisons.items())), "mismatches": failures,
    }, indent=2))
    if unexpected := branches.keys() - BRANCHES:
        raise SystemExit(f"unrecognized reference branches: {', '.join(sorted(unexpected))}")
    if not args.replay and args.mutations >= 256 and (missing := BRANCHES - branches.keys()):
        raise SystemExit(f"unreached branches: {', '.join(sorted(missing))}")
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")


if __name__ == "__main__":
    main()
