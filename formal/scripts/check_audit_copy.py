#!/usr/bin/env python3
"""Check that Audit/Pin28e21de/ is the audited scheme, word for word.

Each copy differs from its original only by a header comment, its imports of the other copies and the
namespace `leanSphincs.Audit28e21de`. This script undoes those three edits and compares the git blob ID of
the result with the original's, which anyone can read with `git rev-parse 28e21de:formal/Scheme/Spec.lean`.
"""

import hashlib
from pathlib import Path
import re
import sys

FORMAL = Path(__file__).resolve().parents[1]
PIN = "28e21de"
ORIGINALS = {  # git blob IDs at the audit pin
    "Keccak": "c25b6ef3bcfd87c31433f094d00cf9d3b261d43e",
    "Shake": "0a6f72a892ae42add88f55caf60730fb282a79b7",
    "Spec": "e0a05f3f0523de74b735e7e696c282b4bf7a1022",
}
HEADER = re.compile(r"/-! Verbatim copy of `formal/Scheme/\w+\.lean` at audit pin `" + PIN + r"`.*?-/\n\n", re.S)


def original(text):
    text, headers = HEADER.subn("", text, count=1)
    if headers != 1:
        raise ValueError("missing the copy's header")
    text = text.replace(f"public import Audit.Pin{PIN}.", "public import Scheme.")
    return text.replace(f"leanSphincs.Audit{PIN}.", "leanSphincs.")


def blob_id(text):
    data = text.encode()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def main():
    failures = 0
    for name, expected in ORIGINALS.items():
        copy = FORMAL / f"Audit/Pin{PIN}/{name}.lean"
        actual = blob_id(original(copy.read_text(encoding="utf-8")))
        status = "ok" if actual == expected else f"differs ({actual})"
        print(f"{copy.relative_to(FORMAL)}: {PIN}:formal/Scheme/{name}.lean {expected} {status}")
        failures += actual != expected
    if failures:
        sys.exit("an audit copy is not the audited file")


if __name__ == "__main__":
    main()
