#!/usr/bin/env python3
"""Regenerate the runner fixtures in Tests/ from upstream's Python reference signer (`evm/sphincs.py`,
through `pysphincs`, which only swaps in faster sponges). No Lean code computes an expected value.

    python3 scripts/make_fixtures.py searches    Tests/SigningSearches.jsonl
    python3 scripts/make_fixtures.py corpus      Tests/RunnerCorpus.jsonl
    python3 scripts/make_fixtures.py automated   Tests/AutomatedKeygen.jsonl (2^20 leaves; use --workers)

`searches` places requests around the first successful counters it finds, so each fixture checks an
exact limit, one attempt short of it, a start on the success, counter wrap-around and the 16-bit
boundary of the randomizer's low lane. `corpus` keeps the hash cases of the existing corpus and
recomputes their outputs, signs with two keys (seeds derived from fixed labels) and adds tampered
variants, and adds the vectors of Tests/Spec.lean. Every expected answer comes from sphincs.py.
"""

import argparse
import hashlib
import json
import re
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from pysphincs import A, K, LAYERS, N, SIG, V, sphincs

FORMAL = Path(__file__).resolve().parents[1]
TESTS = FORMAL / "Tests"


def line(request, expected):
    return json.dumps({"request": request, "expected": expected}, separators=(",", ":"))


# Signing searches. These mirror Gen.randomizer and Gen.wotsCounter with an explicit limit and start.

def randomizer(P, root, height, m, limit, start):
    mod = 2 ** (8 * N)
    R = start
    for _ in range(limit):
        Rb = R.to_bytes(N, "big")
        index, indices = sphincs.digest(Rb, P, root, m)
        if sphincs.position(index, 2)[1] < 2 ** height:
            return {"R": Rb.hex(), "index": index, "indices": indices}
        R = (R + 1) % mod
    return None


def wots_counter(P, layer, tree, leaf, M, limit, start):
    for c in range(start, start + limit):
        digits = sphincs.digits(P, layer, tree, leaf, M, (c % 2 ** 32).to_bytes(4, "big"))
        if sum(digits) == sphincs.T:
            return {"counter": c, "digits": digits}
    return None


def successes(test, start, count, bound):
    found, value = [], start
    while len(found) < count:
        if value - start > bound:
            raise SystemExit("no success within the search bound")
        if test(value):
            found.append(value)
        value += 1
    return found


def searches():
    P, root = bytes(range(N)), bytes(range(N, 2 * N))
    m = bytes(range(sphincs.MSG_LEN))
    rows = []

    def rand(height, start, limit, message=m):
        request = {"op": "randomizer", "P": P.hex(), "root": root.hex(), "message": message.hex(),
                   "height": height, "start": start, "limit": limit}
        rows.append(line(request, randomizer(P, root, height, message, limit, start)))

    def leaf_ok(height, message=m):
        return lambda R: sphincs.position(sphincs.digest(R.to_bytes(N, "big"), P, root, message)[0], 2)[1] < 2 ** height

    for height in (12, 15, 17, 19):
        s1, s2, s3 = successes(leaf_ok(height), 1, 3, 1 << 16)
        rand(height, 1, 0)                      # no attempts
        rand(height, 1, s1 - 1)                 # one attempt short
        rand(height, 1, s1)                     # exactly enough
        rand(height, s1, 1)                     # a start on the success
        rand(height, s1 + 1, s2 - s1)           # the next success, exactly
        rand(height, s1 + 1, s2 - s1 - 1)       # one short of it
        rand(height, s2 + 1, s3 - s2 + 8)       # with spare attempts
        rand(height, 2 ** (8 * N) - 3, 3 + s1 + 1)   # wrapping modulo 2^(8N)
    rand(LAYERS[2], 0, 1)                       # every leaf is kept
    rand(0, 3, 16)                              # only leaf 0 is kept
    # Across the low 16-bit lane of R: a message whose first success from 65534 is past 65535.
    for k in range(256):
        message = bytes([k]) + m[1:]
        test = leaf_ok(15, message)
        if not test(65534) and not test(65535):
            crossing = successes(test, 65536, 1, 1 << 14)[0]
            rand(15, 65534, crossing - 65534 + 1, message)
            rand(15, 65534, crossing - 65534, message)
            break
    rand(17, 1, 8, bytes(range(sphincs.MSG_LEN + 1)))   # the search does not check the length

    leafM = bytes(range(N))

    def wots(start, limit, message=leafM):
        request = {"op": "wotsCounter", "P": P.hex(), "layer": 1, "tree": 123, "leaf": 17,
                   "message": message.hex(), "start": start, "limit": limit}
        rows.append(line(request, wots_counter(P, 1, 123, 17, message, limit, start)))

    def sums_to_target(message):
        return lambda c: sum(sphincs.digits(P, 1, 123, 17, message, (c % 2 ** 32).to_bytes(4, "big"))) == sphincs.T

    c1, c2 = successes(sums_to_target(leafM), 0, 2, 1 << 20)
    wots(c1, 0)
    wots(max(c1 - 1, 0), 1)
    wots(max(c1 - 1, 0), 2)
    for k in range(min(9, c1 + 1)):             # starts up to eight before the success, limits 4 and 8
        wots(c1 - k, 4)
        wots(c1 - k, 8)
    wots(c1 + 1, c2 - c1)
    wots(c1 + 1, c2 - c1 - 1)
    wots(2 ** 32 - 1, c1 + 2)                   # the counter wraps in be 4 but is returned whole
    wots(2 ** 32 + c1 - 7, 8)
    odd = leafM[:-1]                            # a 19-byte node
    o1 = successes(sums_to_target(odd), 0, 1, 1 << 20)[0]
    wots(max(o1 - 1, 0), 2, odd)
    wots(max(o1 - 1, 0), 4, odd)
    return rows


# The verification corpus.

def spec_vectors():
    """The hex literals of Tests/Spec.lean, by name, and the vectors built from them."""
    text = (TESTS / "Spec.lean").read_text()
    values = {}
    for match in re.finditer(r"^def (\w+) : Bytes := hex (\"[0-9a-f]*\"|\((?:\s*\"[0-9a-f]*\"\s*(?:\+\+)?)+\))",
                             text, re.M):
        values[match.group(1)] = bytes.fromhex("".join(re.findall(r"\"([0-9a-f]*)\"", match.group(2))))
    seed = bytes(0x80 + i for i in range(32))
    message = bytes(0xa0 + i for i in range(sphincs.MSG_LEN))
    layer1 = N + K * (A + 1) * N + (4 + V * N + LAYERS[0] * N)
    high = values["highSignature"]
    sum376 = high[:layer1] + values["sum376Wots"] + high[layer1 + 4 + V * N:]
    sig, pk = values["signature"], values["publicKey"]
    return seed, message, [
        (pk, message, sig),
        (pk, message[::-1], sig),
        (pk, message, sig[:-1] + bytes([sig[-1] ^ 1])),
        (values["highPublicKey"], message, high),
        (values["highPublicKey"], message, sum376),
        (values["highPublicKey"], message, high[:-1]),
        (values["highPublicKey"], message, high + b"\0"),
        (values["rootBitPublicKey"], message, values["rootBitSignature"]),
    ]


def verify_line(pk, m, sig):
    request = {"op": "verify", "pk": pk.hex(), "message": m.hex(), "signature": sig.hex()}
    return line(request, sphincs.verify(pk, m, sig))


def flip(data, index, bit=0):
    out = bytearray(data)
    out[index] ^= 1 << bit
    return bytes(out)


def corpus():
    rows = []
    for old in (TESTS / "RunnerCorpus.jsonl").read_text().splitlines():
        request = json.loads(old)["request"]
        if request["op"] == "keccak":
            rows.append(line(request, sphincs.keccak256(bytes.fromhex(request["data"])).hex()))
        elif request["op"] == "shake":
            rows.append(line(request, sphincs.shake256(bytes.fromhex(request["data"]), request["size"]).hex()))
    for label in (b"leanSPHINCS corpus key 0", b"leanSPHINCS corpus key 1"):
        seed = hashlib.sha256(label).digest()
        pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
        for m in (hashlib.shake_256(label + b" message").digest(sphincs.MSG_LEN), bytes(sphincs.MSG_LEN)):
            sig = sphincs.sign(sk, m)
            assert sig is not None and sphincs.verify(pk, m, sig)
            wots0 = N + K * (A + 1) * N
            for case in [
                (pk, m, sig),
                (pk, m, flip(sig, 0)),                       # the randomizer
                (pk, m, flip(sig, wots0 + 4 + V * N // 2, 3)),   # a chain value of layer 0
                (pk, m, flip(sig, SIG - 1, 7)),              # the last surrogate
                (pk, m, sig[:-1]),
                (pk, m, sig + b"\0"),
                (pk, flip(m, 0), sig),
                (pk[:-1], m, sig),
            ]:
                rows.append(verify_line(*case))
    _, _, vectors = spec_vectors()
    rows.extend(verify_line(*case) for case in vectors)
    return rows


# Automated key generation: 2^20 WOTS leaves, split across worker processes.

def _leaves(job):
    P, S, start, count = job
    return [sphincs.wots_pk(P, S, 2, 0, j) for j in range(start, start + count)]


def automated(workers):
    seed = hashlib.sha256(b"leanSPHINCS automated keygen fixture").digest()
    b = sphincs.AUTOMATED
    o = sphincs.shake256(sphincs.TAG + bytes(N - 12) + bytes([b]) + sphincs.adrs(0, 0, sphincs.KEYS) + seed, N + 32)
    P = o[:N]
    chunk = 1 << 12
    jobs = [(P, seed, start, chunk) for start in range(0, 2 ** b, chunk)]
    with ProcessPoolExecutor(workers) as pool:
        leaves = [leaf for part in pool.map(_leaves, jobs) for leaf in part]
    levels = sphincs.merkle(leaves, sphincs.tree_node(P, 2, 0))
    pk = P + levels[b][0]
    return [line({"op": "prepare", "profile": "automated", "seed": seed.hex()}, {"pk": pk.hex(), "key": 0})]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("fixture", choices=["searches", "corpus", "automated"])
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.fixture == "searches":
        path, rows = TESTS / "SigningSearches.jsonl", searches()
    elif args.fixture == "corpus":
        path, rows = TESTS / "RunnerCorpus.jsonl", corpus()
    else:
        path, rows = TESTS / "AutomatedKeygen.jsonl", automated(args.workers)
    rows = list(dict.fromkeys(rows))            # drop repeated cases, keeping the first
    path.write_text("".join(row + "\n" for row in rows))
    print(f"wrote {len(rows)} cases to {path.relative_to(FORMAL)}")


if __name__ == "__main__":
    main()
