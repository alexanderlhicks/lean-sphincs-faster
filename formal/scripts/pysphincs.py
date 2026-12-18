"""Upstream's Python reference signer `evm/sphincs.py`, with its pure-Python sponges replaced by
pycryptodome's Keccak-256 and hashlib's SHAKE256. Every other definition is sphincs.py's own.

Importing this module checks the replacement sponges against sphincs.py's on inputs around the
rate boundary, so a mismatch stops the caller instead of producing a wrong oracle."""

import hashlib
import sys
from pathlib import Path

from Crypto.Hash import keccak

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "evm"))
import sphincs  # noqa: E402

_keccak256, _shake256 = sphincs.keccak256, sphincs.shake256


def keccak256(data):
    return keccak.new(digest_bits=256, data=bytes(data)).digest()


def shake256(data, length):
    return hashlib.shake_256(bytes(data)).digest(length)


for size in (0, 1, 135, 136, 137, 272):
    data = bytes(range(size % 256)) * (size // 256) + bytes(i % 256 for i in range(size % 256))
    assert keccak256(data) == _keccak256(data), "Keccak-256 replacement differs from sphincs.py"
    for length in (0, 20, 136, 137):
        assert shake256(data, length) == _shake256(data, length), "SHAKE256 replacement differs from sphincs.py"

sphincs.keccak256, sphincs.shake256 = keccak256, shake256

from sphincs import A, K, LAYERS, N, SIG, V  # noqa: E402,F401
