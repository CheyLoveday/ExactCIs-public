# ExactCIs

ExactCIs provides design-aware inference for sparse 2 × 2 tables in Python,
with explicit sampling assumptions, documented interval constructions, and
fail-closed numerical behaviour.

The released package does not claim universal exactness, unconditional coverage
for conditional procedures, clinical validation, or formal verification.

## Start here

| Route | Current status | Read next |
|---|---|---|
| Published package | `version 1.1.2`; Python 3.11–3.13 | [API contract](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/api.md) and the quick start below |
| Development source | The 1.2.0 candidate adds bounded Boschloo OR and Python 3.14 support | [Supported methods](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/methods.md) |
| Checked Boschloo reference | Repository tool requiring actual Lean byte-checker acceptance; bounded refusals remain possible | [Build and call the reference](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/BOSCHLOO_METHOD.md) |
| Formal checking | The November odProof run passed all six checkers for 225 maintained Lean 4.35 roots and the protected Boschloo comparison | [Results and assurance limits](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/formal-verification.md) |
| Release plan | 1.2.0 adds only the agreed Boschloo OR construction with a T1-min outward hull | [Scope and later roadmap](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/roadmap.md) |

The reference is not registered as a stable package method. Lean 4.35 is now
the canonical reference environment, using the tested proof bodies and dependency
pins. The former Lean 4.33 edition is retained as history. Protected comparison
has passed for 42 reviewed Boschloo statement types and their protected meanings.
The standard-library runtime has a separate release qualification. Later matching
tests, one-sided bounds and likelihood-ratio features do not widen the current scope.

## Installation

The unreleased source tree supports Python 3.11 through 3.14 and has zero
runtime dependencies. The currently published `version 1.1.2` metadata
supports Python 3.11 through 3.13; Python 3.14 enters the PyPI contract with
1.2.0. The lower bound is intentional: the public API and typing assume 3.11+.

```bash
python -m pip install exactcis
```

For a reproducible pin to the current release:

<!-- exactcis-version-history:start -->
```bash
python -m pip install exactcis==1.1.2
```
<!-- exactcis-version-history:end -->

For development and documentation checks (from a source checkout):

```bash
uv sync --frozen --extra dev --extra docs
```

## Quick start

The package-wide table orientation is defined before this first calculation:

```text
             outcome +   outcome -
exposed +        a           b
exposed -        c           d
```

Declare the sampling design explicitly. A fixed-margin case-control table uses
the conditional odds-ratio lane:

<!-- exactcis-example:start -->
```python
from exactcis import Design, compute_or_with_policy

result = compute_or_with_policy(
    10,
    2,
    5,
    20,
    design=Design.CASE_CONTROL_FIXED_MARGIN,
)

assert result.lower <= result.point <= result.upper
print(
    f"{result.method} ({result.construction}): "
    f"point={result.point:.6g}  ({result.lower:.6g}, {result.upper:.6g})"
)
```
<!-- exactcis-example:end -->

The same four numbers must not be relabelled as a risk ratio under a
fixed-margin case-control design. For two independent cohort groups, declare
`Design.COHORT_BINOMIAL` and call `compute_rr_with_policy`.

In the 1.2.0 candidate, use `method="boschloo"` to request an exact
unconditional odds-ratio hull for small independent-binomial tables.

<!-- exactcis-example:start -->
```python
from exactcis import Design, compute_or_with_policy

result = compute_or_with_policy(
    1, 1, 1, 1, design=Design.COHORT_BINOMIAL, method="boschloo", alpha=0.05
)
assert result.lower < result.point < result.upper
```
<!-- exactcis-example:end -->

Each finite endpoint has at most 0.001 OR units of outward excess. Calls
that reach the documented capability limits raise `NumericalError`.

## Table orientation

Throughout the package:

```text
             outcome +   outcome -
exposed +        a           b
exposed -        c           d
```

- The odds ratio is `a d / (b c)`, where defined.
- The cohort risk ratio is `[a / (a + b)] / [c / (c + d)]`, where identified.
- Cross-sectional use of the same row-proportion ratio is a prevalence ratio.

Counts must be finite, non-negative integers no larger than `10**12` per cell.
Rows identify the two comparison groups; columns identify outcome status.
Swapping rows reciprocates the OR and risk/prevalence ratio where defined.
For interval constructions with the same symmetry, finite endpoints transform
to `(1 / upper, 1 / lower)`; an absolute-error outer hull does not automatically
inherit that numerical symmetry.
Swapping outcome columns reciprocates the OR. For a risk/prevalence ratio it
instead compares the complementary outcome probabilities, which is generally a
different ratio rather than the reciprocal of the original one.

## Supported designs, estimands, and methods

The machine-readable source of truth is
`exactcis.estimands.method_registry()`. The complete generated table, including
construction, calibration statement, and limitations, is in
[Supported methods](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/methods.md).

| Design | Effect measure | Stable method keys | Default policy method |
|---|---|---|---|
| Fixed-margin case-control | odds ratio | `conditional`, `midp`, `minlike`, `blaker` | `conditional` |
| Cohort, two independent binomials | odds ratio | `wald`, `wald_haldane`, `boschloo` | `wald` |
| Cohort, two independent binomials | risk ratio | `score_rr`, `wald_rr` | `score_rr` |
| Cross-sectional groups | prevalence odds ratio | `wald`, `wald_haldane`, `boschloo` | `wald` |
| Cross-sectional groups | prevalence ratio | `score_rr`, `wald_rr` | `score_rr` |
| Prespecified independent strata | common odds ratio | `mantel_haenszel` | explicit `compute_pooled_or` call |

Risk or prevalence ratios are not identified from fixed-margin retrospective
case-control sampling. Same-study marginal pooling without participant-level
union or dependence information is outside this release.
`compute_pooled_or` accepts one or more strata; a single stratum is valid
mathematically but is usually a modelling mistake when “pooled” was intended.

## Statistical conventions and assumptions

`alpha` is the two-sided significance level, so `alpha=0.05` requests a 95%
confidence set. The numerically certified domain is the open interval
`1e-12 < alpha < 1 - 1e-12`; unsupported extremes raise `ValidationError`
before quantile evaluation or inversion. Conditional methods use Fisher's
noncentral-hypergeometric law and condition on both margins. `conditional`
inverts inclusive equal tails;
`midp` uses half the observed mass in each tail; `minlike` uses inclusive
probability-mass ordering; and `blaker` uses the smaller inclusive tail as its
acceptability ordering.

The Wald methods and the Mantel-Haenszel/Robins-Breslow-Greenland construction
are asymptotic. `score_rr` inverts the Koopman-Nam score statistic for two
independent binomial groups. Conditional and unconditional/asymptotic methods
are not expected to agree by construction.

## Edge cases and numerical behaviour

- Conditional support endpoints map to odds-ratio endpoints `0` and `+∞`.
- Singleton conditional support yields the full confidence set `(0, +∞)`;
  the high-level policy refuses to invent a unique point estimate.
- Empty independent-binomial groups are invalid.
- A risk/prevalence ratio with zero events in both groups has confidence set
  `(0, +∞)` but no policy-level point estimate.
- `ci_wald` adds 0.5 to every cell only when a zero cell is present;
  `ci_wald_haldane` always applies that correction.
- Numerical inversion is bracketed and checked. Failure raises
  `NumericalError`; ExactCIs never returns another method as a fallback.
- A finite configured search-domain limit is never reported as an inferential
  endpoint. Unsupported significance levels fail validation instead.
- Conditional probability evaluation traverses outward from the mode and omits
  only terms that underflow exactly in binary64; returned values are
  bit-identical to the full recurrence. `conditional` and `midp` reject support
  widths above 10,000,000 before preparation; `minlike` and `blaker` reject
  widths above 1,000,000 before ordered-hull preparation. These limits always
  raise `NumericalError`. The ordered-hull evaluation budget can also refuse a
  narrower call, so its width cap is a certification ceiling, not a runtime
  promise. Prefer asymptotic methods when such scales are expected and exact
  conditioning is not required.
- Sparse independent-binomial Wald OR intervals can look successful while
  empirical coverage and failure rates deviate from the nominal 95%; see the
  coverage and timing tables in
  [Supported methods](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/methods.md).

See [API contract](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/api.md)
for return types, exceptions, and individual method examples.

## Experimental and compatibility methods

This release has no retained experimental or compatibility-only method.
Historical evidence-policy, other unconditional, Bayesian-evidence, plotting,
reporting, batch, accelerator, and clinical-adjudication routes are not imported
or shipped.
Unknown method keys fail explicitly and do not participate in automatic
selection.

## API documentation

The stable root API is listed in
[API contract](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/api.md).
Only the package root exports (see `exactcis.__all__`) and
`exactcis.estimands` are stable public surfaces. Other non-underscore
implementation packages under `exactcis.*` have no compatibility promise.
Lower-level registry inspection is available from `exactcis.estimands`;
helpers beginning with an underscore are internal.

## Validation and reproducibility

The release tests cover canonical interior and boundary tables, reciprocal
transformations, confidence-level nesting, endpoint domains, explicit solver
failure, and direct calls to every stable method. Independent fixtures record:

- 80-decimal mpmath finite-support calculations for central and Mid-P limits;
- R `exact2x2` 1.6.8 minimum-likelihood and Blaker results;
- R `PropCIs` 0.3-0 Koopman-Nam score limits; and
- statsmodels 0.14.5 Mantel-Haenszel/RBG results.

Every fixture records its function, options, orientation, definition,
tolerance, generator or derivation, version, and source revision. The release
workflow also executes these README examples against source, wheel, and sdist.

The Boschloo engine has separate
[bounded oracle evidence](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/evidence/u1-qualification.md)
and an [adversarial bank and capability report](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/evidence/u2-capability.md).
These exact reference calculations retain their refusals and inconclusions;
they do not add a production method or activate capability limits.

A [callable checked Boschloo reference](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/BOSCHLOO_METHOD.md) is available
as a repository tool. It returns exact odds-ratio hulls only after actual Lean
byte-checker acceptance, with explicit bounded refusals. It does not register a
package method or activate production capability.

The [roadmap](https://github.com/CheyLoveday/ExactCIs-public/blob/main/docs_md/roadmap.md)
distinguishes that current work from proposed later releases. Kernel acceptance
of a retained example, numerical qualification and comprehensive independent
formal assurance are separate forms of evidence.

## Contributing

See [CONTRIBUTING.md](https://github.com/CheyLoveday/ExactCIs-public/blob/main/CONTRIBUTING.md).
Statistical changes require a stated mathematical definition, an independent
oracle, focused boundary tests, and a separate explanation of any changed
outputs.

## Citation

See [CITATION.cff](https://github.com/CheyLoveday/ExactCIs-public/blob/main/CITATION.cff)
and [CITATION.txt](https://github.com/CheyLoveday/ExactCIs-public/blob/main/CITATION.txt).
Cite the exact version and Git revision analysed. No DOI is assigned yet.

## Licence

ExactCIs is distributed under the
[MIT License](https://github.com/CheyLoveday/ExactCIs-public/blob/main/LICENSE).
