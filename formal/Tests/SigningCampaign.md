# Key generation and signing campaign

Parameters: 20-byte nodes, 40-byte messages, 6772-byte signatures; leanVM bindings 0.25.0 compared.

Seed 20261215: standard-profile keys: 8; automated-profile keys: 1;
6 messages per key (57 signing requests, including wrong-length messages).
A `keygen` or `sign` row counts the public keys or signatures (or refusals) that had to equal fast Lean's.
A `verify` row counts the fresh signatures that verifier had to accept. A mismatch fails the campaign.

| Comparison | Count |
| --- | ---: |
| keygen/fast | 9 |
| keygen/leanVM | 8 |
| keygen/python | 8 |
| keygen/reference | 1 |
| sign/fast | 57 |
| sign/leanVM | 51 |
| sign/python | 51 |
| sign/reference | 1 |
| verify/fast | 54 |
| verify/leanVM | 54 |
| verify/python | 54 |
| verify/reference | 54 |

Mismatches: 0.
