# API contract

All functions use the package table orientation:

```text
             outcome +   outcome -
exposed +        a           b
exposed -        c           d
```

Counts are finite non-negative integers no larger than `10**12` per cell.
`alpha` is the two-sided significance level and must satisfy the certified
numerical contract `1e-12 < alpha < 1 - 1e-12`. Values outside this open
interval raise `ValidationError` before quantile evaluation or inversion.
Extended endpoints are Python `0.0` and `math.inf`. Incoherent designs raise
`DesignError`; unidentified point estimates raise `NonIdentifiableError`;
unsupported method keys raise `UnsupportedMethodError`; and failed numerical
certification raises `NumericalError`. All package errors subclass
`ExactCIsError`. Effect measures use the `Estimand` enum (`OR`, `RR`).

Raw interval functions require a keyword-only `design: Design` argument with
**no** default. Policy helpers (`compute_*_with_policy`, `compute_pooled_or`)
likewise require an explicit design.

## Types and exceptions (root exports)

### `Design` and `Estimand`

- `Design` names the sampling scheme (`CASE_CONTROL_FIXED_MARGIN`,
  `COHORT_BINOMIAL`, `CROSS_SECTIONAL`, `STRATIFIED_CASE_CONTROL`,
  `STRATIFIED_COHORT`).
- `Estimand` names the effect measure: `Estimand.OR` (`"odds_ratio"`) and
  `Estimand.RR` (`"relative_risk"`). Policy results carry the enum on
  `InferenceResult.estimand`.

### `ExactCIsError` hierarchy

All public failures subclass `ExactCIsError` and a natural builtin where useful:

| Exception | Also a… | Typical trigger |
|---|---|---|
| `ExactCIsError` | `Exception` | Base |
| `ValidationError` | `ValueError` | Bad counts, alpha outside certified domain |
| `DesignError` | `ValueError` | Design/estimand/route incoherent |
| `UnsupportedMethodError` | `ValueError` | Unknown or non-stable method key |
| `NonIdentifiableError` | `ValueError` | No unique point (e.g. singleton support) |
| `EmptyConfidenceSetError` | `RuntimeError` | Complete replay proves the Boschloo set empty |
| `NumericalError` | `RuntimeError` | Inversion/certification failed |

`compute_pooled_or` accepts one or more strata; a single stratum is
mathematically valid (Mantel–Haenszel with one table) but is often a modelling
mistake when “pooled” analysis was intended.

Python **3.11+** is required: the public API uses modern typing and standard
library features exercised under that floor. Version 1.2.0 supports Python 3.11 through 3.14.

## Design-aware policy functions

See [policy defaults by sampling design](methods.md#selection-rules).

### `compute_or_with_policy`

Accepts one table, keyword-only `design`, optional registry `method`, and
`alpha`. Fixed-margin case-control sampling estimates a conditional odds ratio;
cohort and cross-sectional rows can explicitly select `method="boschloo"`.
It returns `InferenceResult(point, lower, upper, confidence_level, design,
estimand, method, construction, status)`. Singleton conditional support has a
full confidence set but no unique point, so the policy refuses it.

```python
from exactcis import Design, compute_or_with_policy

result = compute_or_with_policy(12, 5, 8, 10, design=Design.CASE_CONTROL_FIXED_MARGIN)
assert result.lower <= result.point <= result.upper
print(result.method, result.point, result.lower, result.upper)
```

### Processing multiple tables

Call the policy function once per table. Keep the input identifier alongside
each result or failure so you can inspect or retry a refused row.

```python
from exactcis import Design, ExactCIsError, compute_or_with_policy

tables = {"study-a": (12, 5, 8, 10), "study-b": (5, 11, 7, 14)}
results, refusals = {}, {}
for study, table in tables.items():
    try:
        results[study] = compute_or_with_policy(
            *table, design=Design.CASE_CONTROL_FIXED_MARGIN
        )
    except ExactCIsError as exc:
        refusals[study] = str(exc)
```

### `compute_rr_with_policy`

Accepts one independent-group table under `COHORT_BINOMIAL` (risk ratio) or
`CROSS_SECTIONAL` (prevalence ratio) and returns `InferenceResult`.
Fixed-margin retrospective case-control sampling is refused.
Empty groups and two observed zero risks do not produce a policy point.

```python
from exactcis import Design, compute_rr_with_policy

result = compute_rr_with_policy(12, 5, 8, 10, design=Design.COHORT_BINOMIAL)
assert result.lower <= result.point <= result.upper
```

### `compute_pooled_or`

Accepts an iterable of prespecified independent `(a, b, c, d)` strata, a
stratified design, and `alpha`. It returns `PooledORResult` from the
Mantel-Haenszel estimator and Robins-Breslow-Greenland variance. Empty strata,
zero pooled cross-products, and unsupported designs fail explicitly.
The private source profile-likelihood inverter is not shipped or reachable;
this public route is the registry-declared Mantel-Haenszel replacement.

```python
from exactcis import Design, compute_pooled_or

result = compute_pooled_or(
    [(12, 5, 8, 10), (8, 2, 15, 20)],
    design=Design.STRATIFIED_CASE_CONTROL,
)
assert result.lower <= result.point <= result.upper
```

## Boschloo odds-ratio confidence hull

`exact_ci_boschloo(a, b, c, d, alpha, *, design)` returns an outward
`(lower, upper)` hull for `COHORT_BINOMIAL` and `CROSS_SECTIONAL`. The
alpha is the exact rational value of the validated Python float. Each
finite endpoint has at most 0.001 absolute OR units of outward excess,
including float rounding. See the [method limits](methods.md#fixed-margin-certification-limits).

A table where both groups contain only the same outcome returns
`(0.0, math.inf)` through the raw function. The policy route reports the
uncorrected sample OR and raises `NonIdentifiableError` on such tables.
A certified empty set raises `EmptyConfidenceSetError`. An exhausted or
inconclusive calculation raises `NumericalError` with capability diagnostics.

```python
from exactcis import Design, compute_or_with_policy

hull = compute_or_with_policy(1, 1, 1, 1, design=Design.COHORT_BINOMIAL,
                              method="boschloo", alpha=0.05)
assert hull.lower < hull.point < hull.upper
```

## Fixed-margin odds-ratio intervals

These functions require `design=Design.CASE_CONTROL_FIXED_MARGIN`, return a
`(lower, upper)` tuple, and condition on both margins. Support-boundary
observations produce `0` or `+∞`; singleton support produces `(0, +∞)`.
Nonconvergence raises `NumericalError` without fallback.

<!-- exactcis-fixed-margin:start -->
The fixed-margin support width is `min(events, n1) - max(0, events - n0) + 1`.
`conditional` and `midp` refuse widths above 10,000,000. `minlike` and `blaker`
refuse widths above 1,000,000. Both width limits raise `NumericalError`
before support preparation. The ordered-hull evaluation budget can also
refuse a narrower call. On supports larger than two points, unresolved
rank comparisons can leave a wider enclosure than the refinement target.
<!-- exactcis-fixed-margin:end -->


```python
from exactcis import (
    Design,
    exact_ci_blaker,
    exact_ci_conditional,
    exact_ci_midp,
    exact_ci_minlike,
)

table = (12, 5, 8, 10)
design = Design.CASE_CONTROL_FIXED_MARGIN
for method in (
    exact_ci_conditional,
    exact_ci_midp,
    exact_ci_minlike,
    exact_ci_blaker,
):
    lower, upper = method(*table, design=design)
    assert 0 <= lower <= upper
```

`exact_ci_conditional` inverts inclusive equal tails. `exact_ci_midp` includes
half the observed mass in each tail and does not claim exact nominal coverage.
`exact_ci_minlike` and `exact_ci_blaker` invert distinct inclusive outcome
orderings; they are not aliases.

## Product-binomial odds-ratio intervals

`ci_wald` and `ci_wald_haldane` require `COHORT_BINOMIAL` or
`CROSS_SECTIONAL` and return `(lower, upper)`. The former applies a 0.5
correction only when a zero cell occurs; the latter always applies it. Empty
groups or outcome columns are non-estimable. These are asymptotic intervals.

```python
from exactcis import Design, ci_wald, ci_wald_haldane

for method in (ci_wald, ci_wald_haldane):
    lower, upper = method(12, 5, 8, 10, design=Design.COHORT_BINOMIAL)
    assert 0 < lower <= upper
```

## Risk/prevalence-ratio intervals

`ci_score_rr` and `ci_wald_rr` require `COHORT_BINOMIAL` (risk ratio) or
`CROSS_SECTIONAL` (prevalence ratio) and return `(lower, upper)`. Empty groups
are invalid. Zero events in the numerator row give lower endpoint zero; zero
events in the denominator row give upper endpoint infinity; both zero-event
rows give the full set. When both groups contain only events, the score limits
come directly from the saturated score equation. The general score inversion
computes small fitted failure risks directly and refines the ratio bracket
down to adjacent binary64 values. Distinct enclosing values can represent
an interval narrower than the available spacing. Failed score bracketing
raises `NumericalError`.

```python
from exactcis import Design, ci_score_rr, ci_wald_rr

for method in (ci_score_rr, ci_wald_rr):
    lower, upper = method(12, 5, 8, 10, design=Design.COHORT_BINOMIAL)
    assert 0 < lower <= upper
```

## Result types and version

`InferenceResult` and `PooledORResult` are frozen typed dataclasses.
`exactcis.__version__` is read only from `exactcis.__about__`. The root exports
the documented exceptions above and no compatibility aliases.
