#!/usr/bin/env python3
"""Time standard SPHINCS key generation on Linux using disposable test seeds."""

import argparse
from contextlib import contextmanager
import os
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession


@contextmanager
def pinned(binary, cpus, *flags):
    affinity = os.sched_getaffinity(0)
    previous = os.environ.get("LEAN_NUM_THREADS")
    try:
        os.sched_setaffinity(0, cpus)
        os.environ["LEAN_NUM_THREADS"] = str(len(cpus))
        with RunnerSession(binary, *flags) as runner:
            yield runner
    finally:
        os.sched_setaffinity(0, affinity)
        if previous is None:
            del os.environ["LEAN_NUM_THREADS"]
        else:
            os.environ["LEAN_NUM_THREADS"] = previous


def measure(binary, cpus, runs):
    pairs = []
    message = bytes(range(40)).hex()
    with pinned(binary, cpus[:1]) as serial, pinned(binary, cpus, "--parallel") as parallel:
        for i in range(-1, runs):
            seed = "ff" * 32 if i < 0 else i.to_bytes(32, "big").hex()
            request = dict(op="prepare", profile="standard", seed=seed)
            times = {}
            keys = {}
            for runner in ((serial, parallel) if i % 2 == 0 else (parallel, serial)):
                start = perf_counter_ns()
                keys[runner] = runner.request(request)
                times[runner] = (perf_counter_ns() - start) / 1e6
            if keys[serial] != keys[parallel]:
                raise SystemExit(f"Key mismatch at iteration {i}")
            if i >= 0:
                pairs.append((times[serial], times[parallel]))

            # Exercise the retained levels outside the timed region.
            key = keys[serial]
            sign = dict(op="sign", key=key["key"], message=message)
            signature = serial.request(sign)
            if not signature or parallel.request(sign) != signature:
                raise SystemExit(f"Signature mismatch at iteration {i}")
            if not serial.request(dict(op="verify", pk=key["pk"], message=message, signature=signature)):
                raise SystemExit(f"Verification failed at iteration {i}")
    a, b = zip(*pairs)
    print(f"{len(cpus):4} {median(a):10.3f} {median(b):12.3f} "
          f"{median(x / y for x, y in pairs):9.2f}x {sum(y < x for x, y in pairs):4}/{runs}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", choices=("fast", "fast-native"), default="fast-native")
    parser.add_argument("--runs", type=int, default=24)
    parser.add_argument("--cores", type=int, nargs="+")
    args = parser.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    counts = args.cores or [n for n in (1, 2, 4, 8, 16, 32) if n <= len(cpus)]
    if args.runs < 1 or not all(1 <= n <= len(cpus) for n in counts):
        parser.error("Use positive run and CPU counts within the available affinity mask")
    print("CPUs  serial ms  parallel ms   speedup   wins")
    for n in counts:
        measure(FORMAL / ".lake/build/bin" / args.runner, cpus[:n], args.runs)


if __name__ == "__main__":
    main()
