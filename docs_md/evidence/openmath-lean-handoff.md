# ExactCIs Lean handoff for Open Math OS

**Start here.** Check the pinned Lake project, then close the installed-trace
gap for table `(1, 0, 0, 2)`. The target is the Boschloo odds ratio under two
independent binomial rows, with inclusive directional Fisher ordering and the
T1-min outward hull. Use the existing exact endpoint tolerance of `1/1000`
OR units. [Statistical specification](../unconditional_exact_specification.md)
· [Installed-trace obligation](https://github.com/CheyLoveday/ExactCIs-public/issues/81)

The numerical source was merged in [PR #89](https://github.com/CheyLoveday/ExactCIs-public/pull/89)
at [`266d136`](https://github.com/CheyLoveday/ExactCIs-public/tree/266d13677465a7219a67e6aeb62a716eed84e187).
Its tree is identical to the reviewed PR head `b7352d50`. That tree passed
1,554 source tests, all 24 hosted checks and the independent R and Python
reference replays. Lean 4.35 built the F0, FNCH and production audits.
The published 1.2.0 odProof receipt applies to its recorded source. The
1.2.1 six-checker result remains pending.
[Verification record and limits](../formal-verification.md)

## Workspace and first pass

Open Math OS supports project file intake and Lean, and its public description
lists Mathlib 4.34 with its preinstalled Lean setup. Verify **Lean 4.35.0** in the receiving shell
under `formal/` before running this project. The project pins Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and eight other dependency revisions.
Use the project lock. If the hosted Lean tool is fixed to a different version,
record its version and use a shell with the project toolchain, or return the
patch for checking in that environment. [Open Math OS platform notes](https://www.openmathmodel.org/about/)
· [Pinned Lean version](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/lean-toolchain)
· [Lake dependency lock](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/lake-manifest.json)

From the project root, install the development environment using
`uv sync --frozen --extra dev --extra validation`. In an existing checkout,
check the numerical and formal sources against the merged baseline first.

```sh
git diff --exit-code 266d136 -- src/exactcis formal/ExactCIs formal/CarfSpine \
  formal/lean-toolchain formal/lakefile.toml formal/lake-manifest.json \
  tests/references/unconditional/production_trace_v1.json
(cd formal && lake env lean --version)
(cd formal && lake exe cache get --cache-from=master Mathlib)
(cd formal && lake build +ExactCIs.AxiomAudit +ExactCIs.FNCH.ModeMomentsAudit +ExactCIs.Production.AxiomAudit)
(cd formal && lake env lean --root=.. ../tools/openmath/FirstPass.lean)
uv run python tools/check_formal_foundations.py
uv run python -m tools.check_openmath_handoff
uv run pytest -q tests/unconditional/test_correspondence_components.py \
  tests/unconditional/test_packaged_global_hull.py
```

Use all three named audit modules. The Lake default builds the native checker
and has a different import closure. A Mathlib cache hit reuses artifacts for
the pinned dependencies. It can still leave local project modules to build.
Keep compiler and axiom transcripts with the source revision. The existing
Linux Lean workflow runs the same first-pass proof and checks its transcript.
[Workflow and shell semantics](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#jobsjob_idstepsshell) Use
`#print axioms` on the new result and verify its transitive dependencies
against the project's three permitted foundations. A proof-state indicator in
a workspace is a useful intermediate check.
[Lean validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

## Frozen inputs

The [installed trace fixture](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/tests/references/unconditional/production_trace_v1.json)
contains two **HULL** records. Use the first as the proof case and the second
as a control for the opposite directional rejection and structural boundary.
The separate archived native CLI has a FULL case and its own byte protocol.

| Quantity | First HULL |
| --- | --- |
| Design and table | `cohort_binomial`, `(1,0,0,2)` |
| Row sizes and observed successes | `(1,2)`, `(1,0)` |
| Public significance level | Hex `0x1.999999999999ap-4`, exact rational `3602879701896397/36028797018963968` |
| Directional level | `3602879701896397/72057594037927936` |
| Effect partition | 12 cells, five rejected by the greater tail and seven retained |
| Rejected cell selected for the first pass | `00110001100`, closed compact interval `[99/512, 397/2048]` |
| Nuisance cover for that cell | `00, 010, 0110, 0111, 1` in cursor order |
| Finite accepted anchors to prove | `199/1024, 25/128, 13/64, 7/32, 1/4, 1/2` |
| Exact compact bounds | Inner `[199/1024, 1]`, outer `[397/2048, 1]` |
| Returned lower odds ratio | Hex `0x1.ec7676c629dd9p-3`, exact rational `8663496315280857/36028797018963968` |
| Returned upper odds ratio | Tagged positive infinity |

Use the decoded binary64 alpha. Replacing it with the rational `1/10` changes
the signed controls. Keep the preserved hexadecimal endpoint and the exact
rational representative together. The installed fixture records the older
wheel that emitted it. The regression rebuilds the same certificate and
endpoints from the current package.
[Trace regression](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/tests/unconditional/test_correspondence_components.py)

## Proof dependencies and deliverables

```text
Pinned Lean build + installed trace replay
    |
    +-- six finite conditional tails -> strict excluded comparisons
    |       +-- root tensor layout -> five closed cell rejections
    |                                      |
    |                        normalized probability = ideal greater event mass
    |                                      |
    +-- exact witness at six anchors + structural endpoint checks
                                           |
                          retained_sandwich + exact extrema
                                           |
                           odds transport + rounded_lower
                                           |
                    concrete installed HULL contains ideal set
```

### A. Bind the finite comparison and reject the marked cell

Start with [FirstPass.lean](https://github.com/CheyLoveday/ExactCIs-public/blob/main/tools/openmath/FirstPass.lean). Its concrete
statements check the full partition and the selected nuisance cover, including
an omitted-leaf rejection. It shows that the event mass computed from the
six concrete comparisons is strictly below the directional level throughout
the selected cell, uniformly over the closed nuisance interval. The next
step is to identify those comparisons with the actual Fisher tails.

Use
[`BoschlooOrdering`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Unconditional/BoschlooOrdering.lean),
[`ExactObjective.inclusive_cross_product`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Production/ExactObjective.lean)
and
[`ExactObjective.upper_mask_cell_rejection`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Production/ExactObjective.lean).
Prove that the compact cross product in `greaterDifference` has the same sign
as candidate inclusive tail minus observed inclusive tail for the six
`ProductBinomial.Outcome 1 2` values. Use the two `Fin.val` projections to match the natural-pair list to
`Finset.univ`. The Fisher totals in compact coordinates
for totals 0 through 3 are `1-s`, `2-s`, `1+s`, and `s`. The observed
greater-tail score is `s/(2-s)`. Preserve `≤` for event membership and `> 0`
for an excluded comparison. The greater-tail event for this observation
is the singleton `(1,0)` at each positive finite effect.

Bind the actual signed controls from
[`_Model.upper_objective`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/src/exactcis/_unconditional/global_hull.py).
The root tensor has dimensions `2 × 4`. Its row is the first group event count
`x` and its column is `x+y`. The basis scales for effect and nuisance are
`k=1` and `l=9`, the products of the degree 1 and degree 3 binomial
coefficients. The signed binomial weight uses
`sideDenominator-sideNumerator` for the retained outcome and
`-sideNumerator` for excluded outcomes. The package value returned by
`upper_objective(path, direction)` is already restricted in the effect
dimension. Use the root controls for the Lean theorem, then apply the effect
restriction once and each nuisance restriction once. Zero-extend the table
when using the theorem with indices in `ℕ`.

**Exit.** Show
`¬ BoschlooValidity.Accepted (s/(1-s)) (alpha/2) observed` for every positive
finite effect in the selected closed cell. Use compact probability
normalisation and the attained closed nuisance maximum. Pointwise strict
inequality suffices here because the maximum is attained. Use
[`NuisanceSupremum.attained`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Unconditional/NuisanceSupremum.lean)
or prove the equivalent absence of a nuisance witness. Discharge strict inequality at shared dyadic boundaries.
Once this lemma compiles, check the other four rejected cells against the
same premises. The `000` cell touches zero. Use its finite-effect hypothesis
and check zero separately through the structural rule.

### B. Establish the accepted anchors

This task can proceed once the finite event identity in A is fixed. The
greater-tail compact probability for the singleton is
`s*q*(1-q)^2 / ((1-s)*(1-q)+s*q)`. The starter checks the rational inequality
with `q=55/129` at all six finite anchors. Transport that inequality using
the positive compact denominator and the actual product-binomial mass. The
observed less-tail score is 1 and the less-tail event is the entire finite
outcome space. Supply both directional witnesses. Equality at the cutoff
accepts. For this fixed trace an explicit witness avoids formalising another
Sturm computation.

Use
[`Structural.positive_level_iff_supported`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Unconditional/Structural.lean)
for compact endpoints. The recorded observation supports infinity and
excludes zero. For example, at zero it has both a first-row event and a
second-row failure. Include structural anchors only when the support rule
says they qualify. Check the second HULL and the separately retained FULL
case as controls. A FULL result and either structural endpoint use the
tagged effect domain.

**Exit.** Every point in the exact inner anchor set has a proved acceptance
witness under
[`CompleteDomainCoverage.Accepted`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Unconditional/CompleteDomainCoverage.lean).
A moved finite anchor below the accepted frontier should fail the replay.

### C. Compose the first installed hull

Use
[`DyadicReplay.retained_sandwich` and `sandwich_extrema`](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/formal/ExactCIs/Production/DyadicReplay.lean).
Discharge their rejection and acceptance hypotheses with A and B. Retained
cells are possible locations for accepted effects. The first retained lower
edge is `397/2048`, the greatest accepted anchor is 1, and the least
accepted anchor in the recorded inner set is `199/1024`. Prove containment
of the entire ideal accepted set, including cells that meet at their
endpoints. The finite lower bracket in OR units is
`397/1651 ≤ idealLower ≤ 199/825`. Apply `odds_mono` and `rounded_lower`
with the exact rational representing the returned float. The exact witness
excess from the float to the inner anchor is about 0.000751794 OR units.
The upper boundary is structural and needs no finite subtraction.

**Exit.** Give a named theorem for this specific trace. Define `S` as the
compact image of the ideal accepted effects at the recorded side level, with
the observed outcome `(1,0)`. For the exact rational returned lower OR `L`,
the target is `S ⊆ Icc (L/(1+L)) 1`, `1 ∈ S`, and
`0 ≤ beta (sInf S) - L ≤ 1/1000`. Prove `sInf S < 1` from a finite accepted
anchor before using `beta`. The theorem's hypotheses may specify the input
and decoded certificate identity. Supply proofs for strict rejection,
accepted anchors and the retained extrema. A premise assuming the desired
enclosure leaves the task open. If A or B cannot close, return the smallest
remaining typed obligation, the exact commands that reached it and the
failing input.

## Controls and evidence to return

| Control | Expected outcome |
| --- | --- |
| Original asymmetric and opposite-direction HULL fixtures | Reconstruct exact certificates, compact bounds, and returned hexadecimal endpoints. |
| Omit a nuisance leaf or an effect cell | Reject the incomplete partition before applying a containment theorem. |
| Change a signed control or exclude the tied observed outcome | Reject the altered witness or fail the strict sign obligation. |
| Move an accepted anchor below the frontier | Fail greater-tail acceptance even if its rational encoding is valid. |
| Move the binary64 lower endpoint one step inward | Fail the exact outward comparison with the stored outer rational bound. |
| Native Lean HULL, FULL, wrong witness and exhausted budget | Use the [native protocol](https://github.com/CheyLoveday/ExactCIs-public/blob/266d136/tests/references/checked_boschloo_435_v1/replay.json). Check status, byte replies and all 15 counters. Rejected and refused requests carry diagnostics. |

The Python tests already exercise changed witnesses, incomplete partitions,
resource refusal and outward float conversion. For new Lean evidence, run the
named theorem and its axiom audit against the accepted inputs and record the
adverse controls as independent negative checks. The native checker is a
separate path with its own certificate. Treat a replay of its fixtures as
evidence for that checker path.

Return a scoped patch, the elaborated theorem statement with its assumptions,
and logs recording the Lean and Mathlib versions, exact source SHA, commands,
exit statuses and transitive axioms. Lean checking the first trace gives
finite correspondence evidence. The general installed runtime theorem and
the Python-to-binary64 refinement remain separate proof obligations. The
ordered-conditional hull work in [#17](https://github.com/CheyLoveday/ExactCIs-public/issues/17)
and complete accepted-set topology are outside this first pass.
