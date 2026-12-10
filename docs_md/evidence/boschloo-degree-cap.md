# Boschloo checks at the degree cap

The 10 December maintenance wheel returned 141 of 153 cases with total
group size 12 and first group size 1 through 6. For each group the observed
event count was zero, half rounded down, or the entire group. The panel used
alpha 0.01, 0.05 and 0.2. All 12 refusals triggered the 4,096-bit fixed-null
coefficient cap. The endpoint excess limit remained 1/1000 OR units.

The independent oracle evaluated both directional masks at rational nuisance
values from 0 through 1 in increments of 1/16. None of the 108 points one
binary64 step outside a finite returned endpoint had an acceptance witness
on that grid. These probes sample the nuisance domain. The independent topology
comparison still covers all 17 retained hull fixtures.

The panel ran with Python 3.11.11 against the wheel with SHA-256
`5f5083f2253a1e73ea28a16a9b7c901e53e6b9fb0efd4f7e4ed2d58b7042c2d2`.
The wheel's package sources match public PR #86. The result JSON SHA-256 is
`ad03fabde9846a2ff4f362bab3861cd5c6f6cefeed52cb2e1d6a4c1c77912fab`.

From the repository root, run this command with the Python interpreter
from a clean installation of that wheel.

```sh
python -m tools.unconditional_oracle.check_cap_edge --output cap-edge.json
```

[Availability issue](https://github.com/CheyLoveday/ExactCIs-public/issues/83)
