# Supported methods

This table is derived from `exactcis.estimands.method_registry()` and verified
by `tools/check_method_docs.py`. The registry—not this rendered page—is the
machine-readable source of truth.

<!-- exactcis-method-table:start -->
| design | effect measure | method key | construction | status | point estimator | interval/test type | coverage/calibration statement | principal limitations |
|---|---|---|---|---|---|---|---|---|
| case_control_fixed_margin | odds ratio | `conditional` | Equal-tail inversion of the Fisher noncentral hypergeometric law | stable | conditional maximum-likelihood estimate | conditional exact confidence interval | Tail probabilities are computed under fixed margins; discreteness can make coverage conservative. | Conditions on both margins and does not claim unconditional coverage. |
| case_control_fixed_margin | odds ratio | `midp` | Mid-P equal-tail inversion of the Fisher noncentral hypergeometric law | stable | conditional maximum-likelihood estimate | conditional mid-P confidence interval | Mid-P reduces discreteness but is not guaranteed to attain nominal coverage for every parameter value. | Conditions on both margins; mid-P is not a fully exact coverage guarantee. |
| case_control_fixed_margin | odds ratio | `minlike` | Fisher-Irwin minimum-likelihood ordering under the conditional law | stable | conditional maximum-likelihood estimate | numerically certified interval hull of the inverted ordered conditional exact confidence set | Inverts an inclusive probability-mass ordering at fixed margins. | Discrete ordering can yield non-smooth endpoints and conservative coverage. |
| case_control_fixed_margin | odds ratio | `blaker` | Blaker acceptability ordering under the conditional law | stable | conditional maximum-likelihood estimate | numerically certified interval hull of the inverted ordered conditional exact confidence set | Inverts inclusive Blaker acceptability ordering at fixed margins. | Discrete ordering can yield non-smooth endpoints and conservative coverage. |
| cohort_binomial | odds ratio | `wald` | Log-Wald interval with a 0.5 correction only when any cell is zero | stable | sample odds ratio, corrected on zero-cell tables | asymptotic confidence interval | First-order normal approximation on the log-odds-ratio scale. | Can be inaccurate for sparse data; the zero-cell correction changes the target estimator. |
| cohort_binomial | odds ratio | `wald_haldane` | Log-Wald interval after adding 0.5 to every cell | stable | Haldane-Anscombe corrected odds ratio | asymptotic confidence interval | First-order normal approximation after a fixed continuity correction. | The correction is applied even without zero cells and can matter in small samples. |
| cohort_binomial | odds ratio | `boschloo` | Inversion of inclusive directional Fisher tail orderings under the product-binomial null | stable | uncorrected sample odds ratio | certified outward hull of the unconditional exact confidence set | The probability of returning a hull that misses the true effect is at most alpha under the declared independent-binomial model. | Conditions on positive exposure-group totals for cross-sectional tables. Exact arithmetic and endpoint precision caps can refuse. |
| cohort_binomial | risk ratio | `score_rr` | Koopman-Nam inversion of the independent-binomial score statistic | stable | sample risk ratio | score confidence interval | Score-test inversion for two independent binomial groups. | Requires non-empty groups; discreteness is not modelled as an exact conditional law. |
| cohort_binomial | risk ratio | `wald_rr` | Log-Wald interval for two independent binomial risks | stable | sample risk ratio with zero-triggered correction for finite-side calculation | asymptotic confidence interval | First-order normal approximation on the log-ratio scale. | Can be inaccurate for sparse data; structural zero and infinity endpoints are retained. |
| cross_sectional | prevalence odds ratio | `wald` | Log-Wald interval with a 0.5 correction only when any cell is zero | stable | sample odds ratio, corrected on zero-cell tables | asymptotic confidence interval | First-order normal approximation on the log-odds-ratio scale. | Can be inaccurate for sparse data; the zero-cell correction changes the target estimator. |
| cross_sectional | prevalence odds ratio | `wald_haldane` | Log-Wald interval after adding 0.5 to every cell | stable | Haldane-Anscombe corrected odds ratio | asymptotic confidence interval | First-order normal approximation after a fixed continuity correction. | The correction is applied even without zero cells and can matter in small samples. |
| cross_sectional | prevalence odds ratio | `boschloo` | Inversion of inclusive directional Fisher tail orderings under the product-binomial null | stable | uncorrected sample odds ratio | certified outward hull of the unconditional exact confidence set | The probability of returning a hull that misses the true effect is at most alpha under the declared independent-binomial model. | Conditions on positive exposure-group totals for cross-sectional tables. Exact arithmetic and endpoint precision caps can refuse. |
| cross_sectional | prevalence ratio | `score_rr` | Koopman-Nam inversion of the independent-binomial score statistic | stable | sample prevalence ratio | score confidence interval | Score-test inversion for two independent binomial groups. | Requires non-empty groups; discreteness is not modelled as an exact conditional law. |
| cross_sectional | prevalence ratio | `wald_rr` | Log-Wald interval for two independent binomial risks | stable | sample prevalence ratio with zero-triggered correction for finite-side calculation | asymptotic confidence interval | First-order normal approximation on the log-ratio scale. | Can be inaccurate for sparse data; structural zero and infinity endpoints are retained. |
| stratified_case_control | common odds ratio | `mantel_haenszel` | Mantel-Haenszel common odds ratio with Robins-Breslow-Greenland variance | stable | Mantel-Haenszel common odds ratio | asymptotic stratified confidence interval | Large-sample normal approximation for prespecified independent strata. | Requires positive pooled cross-products and a defensible common-effect model. |
| stratified_cohort | common odds ratio | `mantel_haenszel` | Mantel-Haenszel common odds ratio with Robins-Breslow-Greenland variance | stable | Mantel-Haenszel common odds ratio | asymptotic stratified confidence interval | Large-sample normal approximation for prespecified independent strata. | Requires positive pooled cross-products and a defensible common-effect model. |
<!-- exactcis-method-table:end -->

## Boschloo odds-ratio hull

Choose `boschloo` for an odds ratio under the independent-binomial model.
Cross-sectional calculations condition on fixed positive exposure-group
totals. Each directional test uses inclusive Fisher tail ordering and half
the two-sided alpha. The ideal procedure has coverage at least `1 - alpha`.
A bounded call controls the event of returning a hull that misses the true
effect at probability at most `alpha`.

The accepted set can be disconnected. The interval encloses its hull, with
the absolute excess bound shown below. Reciprocal orientations apply the
same bound separately on their own OR scales. A search can refuse before
finding a qualifying hull. Neutral tables with both positive groups and a
single observed outcome class return the full domain without polynomial
construction.

## Selection rules

The high-level policy selects stable methods. Stratified pooling requires a
call to `compute_pooled_or`.

<!-- exactcis-selection:start -->
| Sampling design | Effect measure | Default policy method |
|---|---|---|
| case_control_fixed_margin | odds ratio | `conditional` |
| cohort_binomial | odds ratio | `wald` |
| cross_sectional | prevalence odds ratio | `wald` |
| cohort_binomial | risk ratio | `score_rr` |
| cross_sectional | prevalence ratio | `score_rr` |
<!-- exactcis-selection:end -->

## Numerical behaviour at extreme alpha

Wald and Mantel–Haenszel intervals evaluate the normal quantile in the
lower tail when the significance level is close to either end of the
supported range. For very narrow finite intervals, the implementation
encloses the centre and rounds the bounds outwards on the ratio scale.
Wider intervals also enclose the bounds at the switch between calculations.
If a pooled upper limit overflows, the API raises `NumericalError` with
`method="mantel_haenszel"` and `side="upper"`. These rules address numerical
precision in the asymptotic constructions.

For score RR, trial ratios within 64 binary64 spacings of the rounded
sample ratio use an exact score comparison against the computed critical
value. When both event counts are positive, the two returned bounds
must enclose the exact sample ratio. The bounds also include the displayed
estimate when rounding the row proportions places it just outside the interval.

## Sparse cohort Wald coverage (illustration)

Log-Wald odds-ratio intervals are **first-order asymptotic**. On sparse cohort
tables they often look “fine” (finite endpoints, `status='stable'`) while
**empirical coverage drifts away from the nominal 95%**, and both Wald OR
methods refuse tables with an empty outcome column.

The table below is a Monte Carlo check of unconditional coverage for the true
odds ratio under independent binomial sampling
(`Design.COHORT_BINOMIAL`, `alpha=0.05`). Each row draws 1 000 tables with
`seed=42` using pure-Python Bernoulli sampling; coverage is the fraction of
**successful** intervals that contain the true OR. Failures are empty-column
or other validation/numerical refusals (not counted in the coverage rate).

| n₁ | n₂ | p₁ | p₂ | true OR | `wald` coverage | `wald_haldane` coverage | `wald` fails / 1000 | `wald_haldane` fails / 1000 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 20 | 0.50 | 0.50 | 1 | 94.9% | 95.0% | 0 | 0 |
| 20 | 20 | 0.10 | 0.10 | 1 | 99.7% | 99.7% | 10 | 10 |
| 20 | 20 | 0.05 | 0.20 | 0.211 | 96.9% | 96.9% | 3 | 3 |
| 10 | 10 | 0.10 | 0.10 | 1 | 100% | 100% | 145 | 145 |
| 10 | 40 | 0.05 | 0.05 | 1 | 97.6% | 97.6% | 76 | 76 |
| 15 | 15 | 0.05 | 0.05 | 1 | 100% | 100% | 235 | 235 |
| 50 | 50 | 0.02 | 0.02 | 1 | 100% | 100% | 133 | 133 |
| 30 | 30 | 0.80 | 0.20 | 16 | 97.5% | 96.0% | 0 | 0 |
| 100 | 100 | 0.05 | 0.05 | 1 | 97.6% | 98.2% | 0 | 0 |

**How to read this.** The coverage columns condition on a return. For
example, in the row with 235 refusals, both methods covered the target in
765 of the 1,000 attempts. Always report the refusal denominator too.

<!-- exactcis-sparse:start -->
### Choosing a method for sparse counts

| Situation | Recommendation |
|---|---|
| Fixed margins | Use `conditional` for central exact limits. Consider `minlike` or `blaker` for ordered hulls. Mid-P can undercover. |
| Independent-binomial OR with rare events | Request `boschloo` explicitly for a bounded unconditional exact hull. The default `wald` is approximate. A refusal does not trigger a fallback. |
| Independent-binomial risk or prevalence ratio | Prefer `score_rr` to `wald_rr` for sparse counts. Both use approximations. |
| Empty outcome column with two positive group totals | Direct `exact_ci_boschloo` and the four direct fixed-margin OR intervals return `(0, inf)` under their respective designs. Both Wald OR calls and `compute_or_with_policy` raise `NonIdentifiableError`. |

A full interval gives no information about the odds ratio. The policy API
also requires a point estimate, which is undefined in this case.
<!-- exactcis-sparse:end -->

## Conditional exact runtime (illustration)

<!-- exactcis-conditional-runtime:start -->
Conditional and Mid-P point evaluations walk outward from the conditional
mode. After a binary64 underflow probe succeeds, they skip each remaining
tail once its relative mass rounds to zero. When the probe fails, they
use the full recurrence. Ordered-hull cell bounds use the full support
to enclose masses and ranks across each parameter cell.
<!-- exactcis-conditional-runtime:end -->

## Fixed-margin certification limits

This block is generated from `exactcis._capability`; the tool verifies it in
CI. The ordered-hull width cap is a certification ceiling, not a performance
promise: its evaluation budget can refuse a narrower call when it cannot prove
the endpoint.

<!-- exactcis-capability-table:start -->
| documented capability | value | applicability / failure contract |
|---|---:|---|
| Cell-count bound | `1,000,000,000,000` per cell | `ValidationError` before numerical work |
| Certified alpha domain | `1e-12 < alpha < 1 - 1e-12` | `ValidationError` outside the open domain |
| Preparation support-width cap | `10,000,000` | `conditional`, `midp`; `NumericalError` before support preparation |
| Ordered-hull support-width cap | `1,000,000` | `minlike`, `blaker`; `NumericalError` before ordered-hull preparation |
| Ordered-hull evaluation budget | `50,000` | certification can refuse below the width cap |
| Ordered-hull recursion-depth cap | `64` | one rejection certificate |
| Ordered-hull log-scale refinement target | `2e-12` | scaled by `max(1, abs(log(OR)))`; rank ambiguity can stall refinement |
| Boschloo sample states | `64` | size of the Cartesian outcome space |
| Boschloo degree | `12` | maximum of twice the first group total and both totals |
| Boschloo input bits | `128` | reduced rational numerator plus denominator bits |
| Boschloo coefficient bits | `4,096` | precharged integer coefficient growth |
| Boschloo arithmetic work | `8,000,000` | shared by construction and replay |
| Boschloo effect leaves | `200` | simultaneous leaves in the complete partition |
| Boschloo effect depth | `40` | dyadic subdivisions in effect space |
| Boschloo nuisance depth | `12` | dyadic subdivisions in nuisance space |
| Boschloo finite endpoint excess | `1/1000` OR units | absolute outward bound, including binary64 rounding |
<!-- exactcis-capability-table:end -->

These timings describe the candidate on one machine. For the original
comparison see the [historical timing record](https://github.com/CheyLoveday/ExactCIs-public/blob/2775c60/tools/timing_evidence.json).
The refusal row measures preflight. It says nothing about the time to
construct a hull at the largest permitted support.

<!-- exactcis-timing-table:start -->
Measured on `exactcis==1.2.1` at `68fb125` with Python 3.11.11 on macOS-27.0.1-arm64-arm-64bit (2026-12-13). One direct call per row at alpha 0.05 in a clean wheel installation. Wall time starts after imports with no profiler. These observations are illustrative and machine specific.

| Table / support width | method | seconds | outcome |
|---|---|---:|---|
| `(20, 10, 15, 25); W=31` | `conditional` | 0.00271583 | returns |
| `(100, 50, 80, 120); W=151` | `conditional` | 0.0127673 | returns |
| `(500, 250, 250, 1000); W=751` | `conditional` | 0.112808 | returns |
| `(1500, 1500, 1500, 1500); W=3,001` | `conditional` | 0.339369 | returns |
| `(50000, 50000, 50000, 50000); W=100,001` | `minlike` | 34.0435 | returns |
| `(500000, 500000, 500000, 500000); W=1,000,001` | `minlike` | 6.6666e-05 | raises NumericalError at preflight |
<!-- exactcis-timing-table:end -->

### Ordered hull checks at large support

The [cap-scale record](evidence/ordered-width-1.2.1.json) gives the tested
wheel, exact tables, elapsed times, peak memory and individual probes.
At widths 100,000 and 1,000,000, the largest absolute log-mass errors
over the full supports were 7.23e-10 and 2.38e-8. The second value exceeds
the inflation factor in magnitude and occurs in a tail whose mass rounds
to zero. Over the kernel's active ranges the maximum relative mass error
was below 2.51e-12. Restricting to probabilities at least 1e-15 reduced
that maximum below 6.48e-14. The largest absolute cumulative-tail error
against compensated summation was below 5.34e-15.

For each width W the two row totals and event count equal n = W − 1.
At log odds zero a 60-digit calculation used squared binomial
coefficients relative to the modal mass. The production MinLike and
Blaker bounds dominated all 24 sampled p-values at the ends and centres
of two regions per width and ordering. The regions have half-width 1/n
and centres 0 and 2/√n. The probes check the numerical upper bound.
They establish neither general containment nor endpoint tightness.

To repeat the large check, install the wheel built from the recorded
revision and mpmath 1.3.0 in a fresh environment. From that revision run
`python -I tools/ordered_width_evidence.py --wheel PATH_TO_WHEEL`.
The Linux validation job runs the smaller widths 101 and 10,001.

**Soft guidance.** If conditional support is large enough that a single call is
taking many seconds and an asymptotic comparison is scientifically acceptable
for the design, prefer the design-appropriate asymptotic route (`wald` /
`wald_haldane` for independent-binomial OR; `score_rr` for RR/PR). Do **not**
swap methods silently after a timeout: ExactCIs fails closed; the caller must
choose the construction.
