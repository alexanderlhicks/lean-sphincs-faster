#!/usr/bin/env python3
"""Exercise verifier branches with seeded mutations of valid signatures."""

import sys

from check_runners import FORMAL, SolidityMismatch, check_solidity

sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.campaign import batches, load_native_verifier, mutate_bytes, run_campaign
from hashsig_tools.session import RunnerSession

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


def regrind_counters(request):
    pk, message, sig = (bytes.fromhex(request[field]) for field in FIELDS)
    P, root = pk[:N], pk[N:]
    index, indices = sphincs.digest(sig[:N], P, root, message)
    wots_at = N + K * (A + 1) * N
    offsets = [wots_at]
    for height in LAYERS:
        offsets.append(offsets[-1] + 4 + V * N + height * N)
    fors_root = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:wots_at])

    for target in range(len(LAYERS)):
        candidate = bytearray(sig)
        value = fors_root
        for layer, (start, end) in enumerate(zip(offsets[:-1], offsets[1:], strict=True)):
            tree, leaf = sphincs.position(index, layer)
            counter = sig[start:start + 4]
            old_digits = sphincs.digits(P, layer, tree, leaf, value, counter)
            if layer >= target:
                first = int.from_bytes(counter, "big")
                for step in range(1, 65537):
                    new_counter = sphincs.be32((first + step) % (1 << 32))
                    digits = sphincs.digits(P, layer, tree, leaf, value, new_counter)
                    if sum(digits) == sphincs.T and digits != old_digits:
                        candidate[start:start + 4] = new_counter
                        break
                else:
                    raise ValueError(f"no alternate counter for layer {layer}")
            path = start + 4 + V * N
            wots = sphincs.wots_pk_from_sig(P, layer, tree, leaf, value, bytes(candidate[start:path]))
            if wots is None:
                raise ValueError(f"counter failed the digit check at layer {layer}")
            value = sphincs.climb(wots, leaf, sphincs.chunks(sig[path:end], N), sphincs.tree_node(P, layer, tree))
        yield f"counterRegrind{target}", {**request, "signature": candidate.hex()}


def mutations(corpus, rng, count):
    valid = [row for row in corpus if row["request"]["op"] == "verify" and row["expected"] is True]
    bases = [row["request"] for row in valid]
    standard = [row["request"] for row in valid if row.get("profile") == "standard"]
    if not bases:
        raise ValueError("the corpus needs a valid signature")
    for base in bases:
        yield "valid", base
        yield from regrind_counters(base)
    by_kind = {}
    for kind, field, lo, hi in regions():
        by_kind.setdefault(kind, []).append((field, lo, hi))
    if standard:
        by_kind["surrogate"] = by_kind["topPathHigh"]
    kinds = list(by_kind)
    for i in range(count):
        if i % len(kinds) == 0:
            rng.shuffle(kinds)
        kind = kinds[i % len(kinds)]
        field, lo, hi = rng.choice(by_kind[kind])
        request = rng.choice(standard if kind == "surrogate" else bases).copy()
        request[field] = mutate_bytes(bytes.fromhex(request[field]), lo, hi, rng).hex()
        yield kind, request


def execute(batch, library, binaries, fast_runner="fast"):
    leanvm = load_native_verifier(library, "lpq_sphincs_verify") if library else None
    with RunnerSession(binaries / "ref") as ref, RunnerSession(binaries / fast_runner) as fast:
        results = []
        for kind, request in batch:
            trace = ref.request({**request, "op": "verifyTrace"})
            raw = [bytes.fromhex(request[field]) for field in FIELDS]
            result = {"fast": fast.request(request), "python": sphincs.verify(*raw)}
            if leanvm is not None:
                result["leanVM"] = leanvm(*raw)
            results.append((kind, request, trace, result))
    return results


def solidity_batch(cases):
    try:
        check_solidity([(row["request"], row["expected"]) for row in cases], quiet=True)
    except SolidityMismatch as failure:
        yield {**cases[failure.index], "actual": {"solidity": not cases[failure.index]["expected"]}}
        yield from solidity_batch(cases[:failure.index] + cases[failure.index + 1:])


def solidity_disagreements(cases):
    for batch in batches(cases, 512):
        yield from solidity_batch(batch)


def main():
    run_campaign(
        description=__doc__, formal=FORMAL, corpus="RunnerCorpus.jsonl",
        mutate=mutations, execute=execute, batch_size=48, branches=BRANCHES, coverage_min=256,
        coverage_notes=["The surrogate row uses only standard-profile fixtures. The high top-path row uses any fixture.",
                        "Each counter regrind changes the WOTS digits at the named layer and passes all digit checks."],
        expected_exit=lambda kind: "root" if kind.startswith("counterRegrind") else None,
        solidity_compatible=lambda request: len(request["pk"]) == 4*N and len(request["message"]) == 2*sphincs.MSG_LEN,
        solidity_disagreements=solidity_disagreements,
    )


if __name__ == "__main__":
    main()
