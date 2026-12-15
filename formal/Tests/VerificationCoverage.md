# Verification regions and observed exits

Rows identify the region changed. Columns count the exit reported by the reference runner.
The surrogate row uses only standard-profile fixtures. The high top-path row uses any fixture.
A `counterRegrind` row replaces one layer's WOTS counter by another whose digits also sum to T, so the
layer's chains run from the wrong positions and a later check must reject.

| Region | pkLength | messageLength | signatureLength | digits0 | digits1 | digits2 | root | accept | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| chain0 | 0 | 0 | 0 | 0 | 711 | 1 | 0 | 0 | 712 |
| chain1 | 0 | 0 | 0 | 0 | 0 | 711 | 1 | 0 | 712 |
| chain2 | 0 | 0 | 0 | 0 | 0 | 0 | 712 | 0 | 712 |
| counter0 | 0 | 0 | 0 | 710 | 2 | 0 | 0 | 0 | 712 |
| counter1 | 0 | 0 | 0 | 0 | 713 | 0 | 0 | 0 | 713 |
| counter2 | 0 | 0 | 0 | 0 | 0 | 711 | 1 | 0 | 712 |
| counterRegrind0 | 0 | 0 | 0 | 0 | 713 | 0 | 0 | 0 | 713 |
| counterRegrind1 | 0 | 0 | 0 | 0 | 0 | 712 | 1 | 0 | 713 |
| counterRegrind2 | 0 | 0 | 0 | 0 | 0 | 0 | 713 | 0 | 713 |
| forsPath | 0 | 0 | 0 | 710 | 2 | 0 | 0 | 0 | 712 |
| forsSecret | 0 | 0 | 0 | 711 | 1 | 0 | 0 | 0 | 712 |
| message | 0 | 0 | 0 | 711 | 1 | 0 | 0 | 0 | 712 |
| messageLength | 0 | 713 | 0 | 0 | 0 | 0 | 0 | 0 | 713 |
| path0 | 0 | 0 | 0 | 0 | 712 | 0 | 0 | 0 | 712 |
| path1 | 0 | 0 | 0 | 0 | 0 | 712 | 0 | 0 | 712 |
| pkLength | 712 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 712 |
| pkRoot | 0 | 0 | 0 | 712 | 1 | 0 | 0 | 0 | 713 |
| pkSeed | 0 | 0 | 0 | 712 | 1 | 0 | 0 | 0 | 713 |
| randomizer | 0 | 0 | 0 | 711 | 1 | 0 | 0 | 0 | 712 |
| signatureLength | 0 | 0 | 712 | 0 | 0 | 0 | 0 | 0 | 712 |
| surrogate | 0 | 0 | 0 | 0 | 0 | 0 | 713 | 0 | 713 |
| topPathHigh | 0 | 0 | 0 | 0 | 0 | 0 | 712 | 0 | 712 |
| topPathLow | 0 | 0 | 0 | 0 | 0 | 0 | 712 | 0 | 712 |
| valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 60 | 60 |
| **Total** | 712 | 713 | 712 | 4977 | 2858 | 2847 | 3565 | 60 | 16444 |
