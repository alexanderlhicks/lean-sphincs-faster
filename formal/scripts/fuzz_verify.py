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
BRANCHES = ("pkLength", "messageLength", "signatureLength", "digits0", "digits1", "digits2", "root", "accept")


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
        ])
        if layer == len(LAYERS) - 1:
            upper = path + sphincs.STANDARD * N
            ranges.extend([
                ("topPathLow", "signature", path, upper),
                ("topPathHigh", "signature", upper, path + height * N),
            ])
        else:
            ranges.append((f"path{layer}", "signature", path, path + height * N))
        offset = path + height * N
    assert offset == sphincs.SIG
    return ranges


def layer_inputs(pk, message, signature):
    """For each hypertree layer: its tree, leaf, the message its one-time key signs, and its counter's offset."""
    P, root = pk[:N], pk[N:]
    index, indices = sphincs.digest(signature[:N], P, root, message)
    at = N + K * (A + 1) * N
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, signature[N:at])
    layers = []
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        layers.append((tree, leaf, M, at))
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, signature[at:at + 4 + V * N])
        if M is None:
            raise ValueError("a regrind base must be a valid signature")
        M = sphincs.climb(M, leaf, sphincs.chunks(signature[at + 4 + V * N:at + 4 + V * N + height * N], N),
                          sphincs.tree_node(P, layer, tree))
        at += 4 + V * N + height * N
    return layers


def regrind(request, layer, rng):
    """Replace the counter of `layer` by another counter whose digits also sum to T. The layer's chains then
    run from the wrong positions: the next layer's digit check, or the final root comparison, must reject."""
    pk, message, signature = (bytes.fromhex(request[field]) for field in FIELDS)
    tree, leaf, M, at = layer_inputs(pk, message, signature)[layer]
    original = signature[at:at + 4]
    counter = rng.randrange(2**32)
    while True:
        candidate = counter.to_bytes(4, "big")
        if candidate != original and sum(sphincs.digits(pk[:N], layer, tree, leaf, M, candidate)) == sphincs.T:
            break
        counter = (counter + 1) % 2**32
    return {**request, "signature": (signature[:at] + candidate + signature[at + 4:]).hex()}


def mutations(corpus, rng, count):
    valid = [row for row in corpus if row["request"]["op"] == "verify" and row["expected"] is True]
    bases = [row["request"] for row in valid]
    standard = [row["request"] for row in valid if row.get("profile") == "standard"]
    if not bases:
        raise ValueError("the corpus needs a valid signature")
    for base in bases:
        yield "valid", base
    by_kind = {}
    for kind, field, lo, hi in regions():
        by_kind.setdefault(kind, []).append((field, lo, hi))
    if standard:
        by_kind["surrogate"] = by_kind["topPathHigh"]
    for layer in range(len(LAYERS)):
        by_kind[f"counterRegrind{layer}"] = [("signature", layer, None)]
    kinds = list(by_kind)
    for i in range(count):
        if i % len(kinds) == 0:
            rng.shuffle(kinds)
        kind = kinds[i % len(kinds)]
        field, lo, hi = rng.choice(by_kind[kind])
        request = rng.choice(standard if kind == "surrogate" else bases).copy()
        if kind.startswith("counterRegrind"):
            yield kind, regrind(request, lo, rng)
            continue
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


def write_coverage_table(path, by_kind):
    kinds = sorted({kind for kind, _ in by_kind})
    branches = [*BRANCHES, *sorted({branch for _, branch in by_kind} - set(BRANCHES))]
    lines = [
        "# Verification regions and observed exits", "",
        "Rows identify the region changed. Columns count the exit reported by the reference runner.",
        "The surrogate row uses only standard-profile fixtures. The high top-path row uses any fixture.",
        "A `counterRegrind` row replaces one layer's WOTS counter by another whose digits also sum to T, so the",
        "layer's chains run from the wrong positions and a later check must reject.", "",
        "| Region | " + " | ".join(branches) + " | Total |",
        "| --- | " + " | ".join(["---:"] * (len(branches) + 1)) + " |",
    ]
    totals = [0] * len(branches)
    for kind in kinds:
        counts = [by_kind[kind, branch] for branch in branches]
        lines.append("| " + " | ".join(map(str, [kind, *counts, sum(counts)])) + " |")
        totals = [total + count for total, count in zip(totals, counts, strict=True)]
    lines.append("| **Total** | " + " | ".join(map(str, [*totals, sum(totals)])) + " |")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, default=FORMAL / "Tests/RunnerCorpus.jsonl")
    parser.add_argument("--extra-corpus", type=Path, action="append", default=[],
                        help="more verification rows, such as the fresh signatures of fuzz_sign.py --emit-valid")
    parser.add_argument("--replay", type=Path, help="re-evaluate saved requests in every selected verifier")
    parser.add_argument("--seed", type=int, default=829)
    parser.add_argument("--mutations", type=int, default=4096)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--mismatches", type=Path, default=FORMAL / ".lake/verify-mismatches.jsonl")
    parser.add_argument("--coverage-table", type=Path, help="write the mutation-by-exit Markdown table")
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
        corpus = [json.loads(line) for path in [args.corpus, *args.extra_corpus]
                  for line in path.read_text().splitlines()]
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
    if args.coverage_table:
        write_coverage_table(args.coverage_table, by_kind)
    if unexpected := branches.keys() - set(BRANCHES):
        raise SystemExit(f"unrecognized reference branches: {', '.join(sorted(unexpected))}")
    if not args.replay and args.mutations >= 256 and (missing := set(BRANCHES) - branches.keys()):
        raise SystemExit(f"unreached branches: {', '.join(sorted(missing))}")
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")


if __name__ == "__main__":
    main()
