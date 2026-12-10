# Ordered confidence-set hull: specification

This page describes the contract and current accuracy limits of
`exact_ci_minlike` and `exact_ci_blaker`.

## 1. Objects

Fix a table `(a, b, c, d)` with margins `n1 = a + b`, `n0 = c + d`,
`m = a + c`, a significance level `alpha` in the certified domain, and an
ordering (minimum-likelihood or Blaker). Let `p(eta)` be the inclusive ordered
conditional p-value at log odds ratio `eta`, computed with the frozen tie
policy: a support point is included when its rank is no greater than

```
threshold(eta) = nextafter(rank_eta(a) * (1.0 + 1e-10), inf)
```

Three objects are distinct and must never be conflated.

1. **Accepted set.** `A = { eta : p(eta) >= alpha }`, a subset of the extended
   real line. It may be disconnected.
2. **Ideal hull.** `H = [inf A, sup A]`, the smallest closed order interval
   containing `A`, with infima and suprema taken in the extended reals.
3. **Returned interval.** A pair of binary64 values `(L, U)` on the odds-ratio
   scale, an outward-certified numerical enclosure of `H`.

## 2. Contract for the returned interval

R1. **Containment.** Every element of `A` lies in `[L, U]` after mapping to the
    odds-ratio scale. Equivalently `L <= exp(inf A)` and `exp(sup A) <= U`.

R2. **Structural endpoints are exact.** If the observed count sits at the lower
    support bound, `L == 0.0` exactly. If at the upper support bound,
    `U == inf` exactly. If the conditional support is a single point, the
    returned interval is `(0.0, inf)` exactly.

R3. **Endpoint excess.** The target for a finite endpoint is a log-scale
    separation of at most `_ROOT_TOL * max(1.0, |log endpoint|)` between an
    accepted inner witness and an outer frontier. With two support points,
    MinLike and Blaker both rank the points by their probability masses.
    Away from the structural endpoint, the mass odds against the observed
    point increase monotonically. The endpoint calculation encloses both
    the bisection frontier and the rational cutoff from the tie factor and
    observed mass threshold.

    For larger supports the current floating envelope may stall and return a
    wider enclosure. An unresolved rank can contribute its entire probability
    to the upper bound. The inflation factor alone therefore supplies no
    endpoint excess bound. [Open endpoint work](https://github.com/CheyLoveday/ExactCIs-public/issues/17).

R4. **No search sentinel.** A finite configured search-domain limit is never
    reported as an inferential endpoint. Structural endpoints follow from the
    observed count and support. Acceptance at a finite search limit on a
    nonstructural side raises `NumericalError`.

R5. **Fail closed.** Exceeding the computation budget raises
    `NumericalError`. An unresolved fringe can remain inside the outer
    enclosure, as described in R3.

R6. **Tie policy frozen.** Point evaluations of `p` use exactly the threshold
    above. No bound construction may narrow it.

## 3. Why first-transition search is insufficient

The previous construction walked outward from the conditional MLE and bisected
the first sign change of `p - alpha`. Two measured facts break it.

- The accepted set can be disconnected. On `(4, 300, 150, 4)` at
  `alpha = 0.01` under minimum-likelihood ordering, `eta = log(0.00229)` is
  accepted while the first transition sits below it. The returned interval
  violated R1.
- Within a maximal segment on which the ordering membership set is constant,
  `p` need not be monotone. On margins `(35, 12, 36)` with observed 31, fixed
  membership segments exhibit interior direction changes. Any construction
  that evaluates `p` only at membership breakpoints therefore has no
  correctness argument.

## 4. Sound enclosure obligations

Any implementation must derive its endpoint from certified rejection, not from
point evaluations alone.

E1. **Rejection certificates.** A region may be excluded from the search only
    when a certified upper bound of `p` over the entire region is below
    `alpha`.

E2. **Conservative floating bounds.** A real-valued bound argument is not
    automatically a floating bound. Certified upper bounds must be computed
    with outward-rounded operations or an explicit, documented roundoff
    inflation whose margin dominates the accumulated evaluation error by
    several orders of magnitude, validated against dense sampling.

E3. **Acceptance extends, never excludes.** Direct evaluations of `p` may be
    used to certify that a point is accepted, extending the hull outward.
    A floating error at the alpha boundary then widens the interval, which is
    the conservative direction. Point evaluations must never shrink it.

E4. **Membership-agnostic bounds.** For Blaker ordering the membership set
    cannot be partitioned by probability-mass tie intercepts alone: ranks are
    cumulative tails, and a complete intercept enumeration must additionally
    cover tail-branch switches of every support point, the observed point's
    branch switch, and threshold crossings. An implementation may avoid the
    enumeration entirely by using bounds that remain sound when membership
    changes inside the region: a point whose membership over the region is
    uncertain contributes its full upper mass bound to the region's `p` upper
    bound and nothing to any lower bound.

E5. **Resolution of membership.** A shrinking region can still contain an
    unresolved rank comparison. A certified accuracy claim requires a measured
    gap to an accepted witness or separate evidence resolving that comparison.

## 5. Assurance

The Lean production library contains real-valued envelope and hull component
lemmas. The release evidence describes their correspondence to the Python
implementation and the remaining numerical bounds. [Formal verification](formal-verification.md)

## 6. Registry wording

The registry `interval_type` for both orderings becomes:

> numerically certified interval hull of the inverted ordered conditional
> exact confidence set

with documentation explaining that the returned interval is an outward-certified
approximation to the smallest interval containing the possibly disconnected
inverted confidence set.
