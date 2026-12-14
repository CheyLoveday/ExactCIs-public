# Changelog

This file records user-facing changes only.

## [1.2.1] - Unreleased

This corrective candidate preserves the public API, defaults, interval
definitions and zero runtime dependencies. It is under evaluation and
no package-index publication or release tag is implied.

### Fixed

- Preserve normal-tail precision near both limits of the supported alpha
  range in Wald and pooled intervals. Compute very narrow log-scale
  intervals on the ratio scale with outward rounding around the estimate.
- Compare score RR trial values exactly near the sample ratio so the
  interval contains the unrounded estimate even at binary64 spacing.
- Preserve confidence-level nesting at the switch between Wald and pooled
  calculations. Keep narrow score RR bounds consistent with the displayed
  point estimate and report pooled overflow as `NumericalError`.

- Compute saturated Koopman–Nam score limits directly and refine narrow
  near-all-event limits down to binary64 spacing. Preserve the small
  score terms for highly unequal group sizes. [#82](https://github.com/CheyLoveday/ExactCIs-public/issues/82)
- Allow two more nuisance subdivisions in Boschloo hull certification. The
  post-release audit grid recovered all 14 previous refusals at the same
  0.001 OR-unit tolerance and shared arithmetic limit. [#83](https://github.com/CheyLoveday/ExactCIs-public/issues/83)
- Refine the MinLike and Blaker two-point hulls and enclose the rational
  cutoff. Refuse a nonstructural endpoint when the finite search limit
  remains accepted. [#17](https://github.com/CheyLoveday/ExactCIs-public/issues/17)

## [1.2.0] - 2026-12-02

Release `exactcis==1.2.0` from tag `v1.2.0`.

### Added

- Add `exact_ci_boschloo` and the explicit `boschloo` OR policy for cohort
  and cross-sectional tables. Certified finite endpoints include rounding
  within 0.001 OR units of outward excess. Bounded searches fail closed.
- Add `EmptyConfidenceSetError` for mathematical emptiness proved by replay.

### Changed

- Extend the supported interpreter and clean-artifact validation matrix through
  Python 3.14 while retaining Python 3.11 as the minimum language target.

### Repository development reference

- Add a callable Boschloo OR hull reference under `formal/`, with exact
  candidate construction, actual Lean literal-byte acceptance and bounded
  refusal semantics. It is a repository tool; it does not add a stable package
  method or establish general producer completeness or full mathematical
  assurance. See the [formal checking results](docs_md/formal-verification.md).

### Documentation

- Add the 23 November odProof results for the checked Boschloo reference,
  including all 225 roots, the protected comparison and four literal CLI
  cases. Record the 1.2.0 production correspondence and checker results.
- Record the completed 225-module, six-checker Lean 4.35 compatibility-copy run
  and its exact source/export identities. Make Lean 4.35 and the tested proof
  bodies/dependency pins canonical for the repository reference; preserve the
  former 4.33 edition and native receipt as history. Protected comparison now
  passes for 42 reviewed Boschloo targets, with critical assurance MET at the
  declared formal scope. The production source has separate release evidence.
- Document the Boschloo-only/T1-min release scope and the later roadmap for
  matching tests, directional bounds and likelihood ratios.
- Correct table-transformation guidance: row swaps reciprocate OR and RR/PR;
  outcome-column swaps reciprocate OR but compare complementary risks for RR/PR.
- Align contribution guidance with the manifest-bound repository checker
  closure and link the current documentation routes.

### Development tooling

- Update the security-tool dependency `msgpack` from 1.2.1 to 1.2.3 for
  [GHSA-j586-36cw-2gc2](https://github.com/msgpack/msgpack-python/security/advisories/GHSA-j586-36cw-2gc2).
  This changes the development lockfile; the package retains zero runtime
  dependencies.

## [1.1.2] - 2026-08-06

Published corrective release (`exactcis==1.1.2`, tag `v1.1.2`). This release
carries forward the 1.1.1 numerical and documentation corrections and adds the
release-pipeline and source-distribution fixes below.

### Changed

- `exact_ci_minlike` and `exact_ci_blaker` now reject support widths above
  1,000,000 before constructing `PreparedMargins`. The earlier refusal avoids
  support-sized allocation for calls that ordered-hull certification must reject.

### Fixed

- Release quality checks now require a full Git history before applying the
  history-secrets reachability allowlist, and the release checkout fetches that
  history explicitly.
- Tests that exercise repository-only tools now skip only when the entire
  `tools/` substrate is deliberately absent. The release build verifies that
  more than 500 tests collect from the extracted source distribution, with the
  expected five module-level skips and no import path back to the checkout.

### Documentation

- Record the `_PREPARE_MAX_WIDTH = 10_000_000` pre-allocation hard limit,
  introduced in 1.1.0 for `conditional` and `midp`. The limit makes oversized
  preparation fail closed portably: macOS can accept an oversized allocation
  optimistically and let the kernel terminate the process instead of raising
  `MemoryError`.

## [1.1.1] - 2026-08-06

Corrective release candidate (`exactcis==1.1.1`, tag `v1.1.1`). The tag was
created, but its protected release workflow failed before publication; 1.1.1
was never published to PyPI and is superseded by 1.1.2.

### Changed

- `exact_ci_minlike` and `exact_ci_blaker` now reject support widths above
  1,000,000 before constructing `PreparedMargins`. The earlier refusal avoids
  support-sized allocation for calls that ordered-hull certification must reject.

### Documentation

- Record the `_PREPARE_MAX_WIDTH = 10_000_000` pre-allocation hard limit,
  introduced in 1.1.0 for `conditional` and `midp`. The limit makes oversized
  preparation fail closed portably: macOS can accept an oversized allocation
  optimistically and let the kernel terminate the process instead of raising
  `MemoryError`.

## [1.1.0] - 2026-08-05

Conditional-numerics correctness and performance release (`exactcis==1.1.0`, tag `v1.1.0`).

`exact_ci_minlike` and `exact_ci_blaker` return wider, corrected intervals on
tables whose inverted confidence set is disconnected. Endpoints move outward
only. Results computed with 1.0.0 for those two methods should be recomputed.

### Changed

- Fisher noncentral hypergeometric evaluation skips terms whose relative log
  mass sits at or below the binary64 underflow floor, certified by an import
  probe with a complete-support fallback; every returned value is bit-identical
  to the full recurrence.
- The conditional MLE inversion uses bracket-safeguarded Newton steps with the
  variance from the same probability traversal, cutting distribution
  evaluations several-fold while keeping the bracket-width certificate and
  failure semantics unchanged.
- `exact_ci_minlike` and `exact_ci_blaker` now return a numerically certified
  interval hull of the complete inverted confidence set, which may be
  disconnected. The previous search stopped at the first transition around the
  conditional MLE and could omit accepted parameters; on `(4, 300, 150, 4)` at
  `alpha = 0.01` the upper endpoint moves from 0.0021641 to 0.0022976. A region
  is now excluded only by a conservative certified bound, direct evaluations
  only ever widen the interval, structural endpoints are exact, and an
  uncertifiable enclosure raises `NumericalError` rather than returning a
  best-effort interval. Contract in `docs_md/ordered_hull_specification.md`;
  registry wording updated accordingly. On connected accepted sets endpoints
  agree with 1.0.0 to better than 3e-8 on the log scale, always outward.
- Fisher noncentral hypergeometric evaluation uses a mode-centred
  adjacent-ratio kernel prepared once per inversion, restoring linear scaling
  in support width (support 3001: 95.1s to 0.29s per conditional interval).
- Root acceptance is certified by the retained sign-changing bracket width, the
  bound on the returned log parameter, instead of function residuals. The score
  gate previously collapsed to an absolute 1e-8 test and refused
  well-conditioned roots near total N of 2e9.
- The Koopman-Nam constrained-MLE discriminant uses cancellation-free
  sum-of-squares forms; the negative-result repair clamp is removed.

### Documentation

- Sparse cohort Wald coverage table and method-selection guidance.
- Conditional exact runtime table and soft threshold notes.
- Explicit Python ≥3.11 floor rationale in the API contract.

## [1.0.0] - 2026-08-04

First stable release (`exactcis==1.0.0`, tag `v1.0.0`).

### Added

- Production install path: `pip install exactcis`.
- Project URLs, absolute documentation links, and published-state README.
- Hardened public numerical and API surface carried forward from the 1.0.0rc2
  candidate (required `design`, cancellation-safe log-choose, scale-aware
  residuals, log-space Wald, 1e12 count bound, sdist without `tools/`).

### Changed

- Development Status classifier is Production/Stable.
- Pre-release install caveats removed from the primary Installation section.

## [1.0.0rc2] - 2026-08-04

Published packaging and numerical hardening release candidate (`exactcis==1.0.0rc2`,
tag `v1.0.0-rc.2`).

### Fixed

- Published README install path and project URLs for PyPI long description.
- Absolute documentation links; sdist no longer ships `tools/`.
- Cancellation-resistant log-binomial coefficients; scale-aware inversion residual gates.
- Log-space Wald OR point and non-finite endpoint rejection.
- Required `design` on raw interval routes; falsy `method` no longer selects defaults.
- Count bound `1e12`; tighter `NumericalError` wrapping; examples print results.

### Changed

- Release-tool tests skip when `tools/` or `.git` are absent (sdist-friendly).

## [1.0.0rc1] - 2026-08-04

Published to PyPI as `exactcis==1.0.0rc1` and tagged `v1.0.0-rc.1` on the
public repository. This remains a pre-release candidate for `1.0.0`.

### Added

- A design-aware public API for fixed-margin case-control, independent-binomial
  cohort and cross-sectional, and prespecified stratified designs.
- Stable conditional, Mid-P, minimum-likelihood, Blaker, Wald odds-ratio,
  Koopman-Nam score risk/prevalence-ratio, Wald risk/prevalence-ratio, and
  Mantel-Haenszel common-odds-ratio routes.
- Typed result objects, explicit method metadata, independent reference
  fixtures, installed-package smoke tests, and artefact-boundary checks.

### Changed

- Method names now identify their statistical construction; conditional,
  asymptotic, and stratified methods are not represented as interchangeable.
- Invalid designs, unidentified estimands, unsupported methods, and numerical
  nonconvergence now raise explicit exceptions. No method silently substitutes
  another construction after failure.
- Significance levels must satisfy the numerically certified open domain
  `1e-12 < alpha < 1 - 1e-12`; unsupported floating-point extremes fail
  validation before quantile evaluation or interval inversion.
- The public pooled route is explicitly the Mantel-Haenszel/RBG construction;
  the private conditional-profile implementation and its search domain are not
  shipped or reachable from the public package.
- The supported interpreter range is Python 3.11 through 3.13.
- The stable runtime is standard-library-only. Development, documentation,
  release, security, and validation dependencies are isolated in named extras.

### Compatibility

- The first public candidate intentionally provides no legacy root aliases.
- Historical policy, plotting, reporting, batching, accelerator, and clinical
  workflow surfaces are omitted rather than retained as compatibility shims.
- No experimental method is selected automatically or shipped as stable.

### Known limitations

- Exact odds-ratio methods condition on both margins and can be conservative;
  Mid-P does not guarantee nominal coverage at every parameter value.
- Wald and stratified intervals are asymptotic and can be inaccurate for sparse
  tables or poorly supported common-effect assumptions.
- Risk and prevalence ratios require independent-binomial group designs.
- Exact full-support summation can be slower for very wide conditional support.
