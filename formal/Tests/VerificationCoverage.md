# Verification regions and observed exits

Rows identify the mutation. Columns count the exit reported by the reference runner.
The surrogate row uses only standard-profile fixtures. The high top-path row uses any fixture.
Each counter regrind changes the WOTS digits at the named layer and passes all digit checks.

| Region | pkLength | messageLength | signatureLength | digits0 | digits1 | digits2 | root | accept | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| chain0 | 0 | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 819 |
| chain1 | 0 | 0 | 0 | 0 | 0 | 819 | 1 | 0 | 820 |
| chain2 | 0 | 0 | 0 | 0 | 0 | 0 | 819 | 0 | 819 |
| counter0 | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 0 | 819 |
| counter1 | 0 | 0 | 0 | 0 | 817 | 2 | 0 | 0 | 819 |
| counter2 | 0 | 0 | 0 | 0 | 0 | 819 | 0 | 0 | 819 |
| counterRegrind0 | 0 | 0 | 0 | 0 | 0 | 0 | 60 | 0 | 60 |
| counterRegrind1 | 0 | 0 | 0 | 0 | 0 | 0 | 60 | 0 | 60 |
| counterRegrind2 | 0 | 0 | 0 | 0 | 0 | 0 | 60 | 0 | 60 |
| forsPath | 0 | 0 | 0 | 817 | 2 | 0 | 0 | 0 | 819 |
| forsSecret | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 0 | 819 |
| message | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 0 | 819 |
| messageLength | 0 | 819 | 0 | 0 | 0 | 0 | 0 | 0 | 819 |
| path0 | 0 | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 819 |
| path1 | 0 | 0 | 0 | 0 | 0 | 818 | 1 | 0 | 819 |
| pkLength | 820 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 820 |
| pkRoot | 0 | 0 | 0 | 819 | 1 | 0 | 0 | 0 | 820 |
| pkSeed | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 0 | 819 |
| randomizer | 0 | 0 | 0 | 818 | 1 | 0 | 0 | 0 | 819 |
| signatureLength | 0 | 0 | 819 | 0 | 0 | 0 | 0 | 0 | 819 |
| surrogate | 0 | 0 | 0 | 0 | 0 | 0 | 819 | 0 | 819 |
| topPathHigh | 0 | 0 | 0 | 0 | 0 | 0 | 819 | 0 | 819 |
| topPathLow | 0 | 0 | 0 | 0 | 0 | 0 | 820 | 0 | 820 |
| valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 60 | 60 |
| **Total** | 820 | 819 | 819 | 5726 | 2461 | 2460 | 3459 | 60 | 16624 |
