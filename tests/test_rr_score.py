"""Release-critical Koopman-Nam risk-ratio checks."""

from __future__ import annotations

import itertools
import math
from decimal import Decimal, localcontext
from fractions import Fraction

import pytest

import exactcis.inference.relative_risk.score as score_module
from exactcis.estimands import Design
from exactcis.estimation import compute_rr_with_policy
from exactcis.exceptions import DesignError, NumericalError, ValidationError
from exactcis.inference.relative_risk import ci_score_rr
from tests.conftest import endpoint, load_reference

COHORT = Design.COHORT_BINOMIAL
# mpmath at 90 decimal digits, starting from the exact binary64 alpha.
_SQUARED_CRITICAL = {
    2e-12: Decimal("49.483962688423246043421502579335578986067977443337"),
    0.05: Decimal("3.8414588206941258652826456860227113580436661382469"),
    0.99: Decimal("0.00015708785790970225655913068537585040250299876223"),
}


@pytest.mark.parametrize("case", load_reference("propcis_rr.json")["cases"])
def test_score_interval_matches_r_propcis_oracle(case) -> None:
    expected = tuple(endpoint(value) for value in case["interval"])
    observed = ci_score_rr(*case["table"], design=COHORT)
    tolerance = 1e-4 if case["boundary"] else 3e-8
    assert observed == pytest.approx(expected, rel=tolerance, abs=5e-10)


def test_score_statistic_matches_defining_equation() -> None:
    a, b, c, d = 12, 5, 8, 10
    ratio = 2.0
    p0 = score_module._constrained_control_risk(a, b, c, d, ratio)
    p1 = ratio * p0
    contrast = a / (a + b) - ratio * c / (c + d)
    variance = p1 * (1 - p1) / (a + b) + ratio**2 * p0 * (1 - p0) / (c + d)
    expected = contrast / math.sqrt(variance)
    assert score_module._score_statistic(a, b, c, d, ratio) == pytest.approx(
        expected, rel=2e-14
    )
    assert expected == pytest.approx(-0.7284411605251533, rel=2e-14)


@pytest.mark.parametrize("a,c", tuple(itertools.product((0, 1, 4, 5), (0, 1, 6, 7))))
def test_score_boundary_cartesian_product(a, c) -> None:
    table = (a, 5 - a, c, 7 - c)
    lower, upper = ci_score_rr(*table, design=COHORT)
    assert 0.0 <= lower <= upper
    if a == 0:
        assert lower == 0.0
    if c == 0:
        assert math.isinf(upper)
    elif a == 0:
        assert math.isfinite(upper)


def test_score_reciprocity_and_confidence_level_nesting() -> None:
    lower, upper = ci_score_rr(12, 5, 8, 10, design=COHORT)
    swapped_lower, swapped_upper = ci_score_rr(8, 10, 12, 5, design=COHORT)
    assert lower == pytest.approx(1 / swapped_upper, rel=2e-9)
    assert upper == pytest.approx(1 / swapped_lower, rel=2e-9)
    ci_90 = ci_score_rr(12, 5, 8, 10, alpha=0.10, design=COHORT)
    ci_95 = ci_score_rr(12, 5, 8, 10, alpha=0.05, design=COHORT)
    ci_99 = ci_score_rr(12, 5, 8, 10, alpha=0.01, design=COHORT)
    assert ci_99[0] < ci_95[0] < ci_90[0]
    assert ci_90[1] < ci_95[1] < ci_99[1]


@pytest.mark.parametrize(
    "a,c,alpha",
    (
        (10**8, 10**8, 0.99),
        (10**12, 10**12, 0.05),
        (10**12, 10**12, 0.99),
        (10**8, 10**12, 0.99),
        (10**12, 10**8, 0.99),
        (10**11, 10**11, 2e-12),
    ),
)
def test_all_event_score_interval_resolves_narrow_limits(a, c, alpha) -> None:
    with localcontext() as context:
        context.prec = 60
        critical_squared = _SQUARED_CRITICAL[alpha]
        expected_lower = float(a / (a + critical_squared))
        expected_upper = float(1 + critical_squared / c)
    lower, upper = ci_score_rr(a, 0, c, 0, alpha, design=COHORT)
    assert abs(lower - expected_lower) <= math.ulp(expected_lower)
    assert abs(upper - expected_upper) <= math.ulp(expected_upper)


def test_all_event_score_reciprocity_and_nesting() -> None:
    a, c = 10**8, 10**9
    lower, upper = ci_score_rr(a, 0, c, 0, 0.05, design=COHORT)
    reverse_lower, reverse_upper = ci_score_rr(c, 0, a, 0, 0.05, design=COHORT)
    assert abs(lower - 1.0 / reverse_upper) <= math.ulp(lower)
    assert abs(upper - 1.0 / reverse_lower) <= math.ulp(upper)
    narrow_lower, narrow_upper = ci_score_rr(a, 0, c, 0, 0.99, design=COHORT)
    assert lower < narrow_lower < 1.0 < narrow_upper < upper


@pytest.mark.parametrize("design", (Design.COHORT_BINOMIAL, Design.CROSS_SECTIONAL))
def test_score_supports_only_identified_independent_group_designs(design) -> None:
    lower, upper = ci_score_rr(12, 5, 8, 10, design=design)
    assert lower < (12 / 17) / (8 / 18) < upper
    with pytest.raises(DesignError, match="requires"):
        ci_score_rr(12, 5, 8, 10, design=Design.CASE_CONTROL_FIXED_MARGIN)


@pytest.mark.parametrize("table", ((0, 0, 1, 4), (1, 4, 0, 0), (0, 0, 0, 0)))
def test_score_rejects_empty_groups(table) -> None:
    with pytest.raises(ValidationError, match="comparison group"):
        ci_score_rr(*table, design=COHORT)


@pytest.mark.parametrize("alpha", (0.0, 1.0, -0.1, math.nan))
def test_score_rejects_invalid_alpha(alpha) -> None:
    with pytest.raises(ValidationError, match="alpha"):
        ci_score_rr(12, 5, 8, 10, alpha=alpha, design=COHORT)


def test_score_inversion_failure_does_not_substitute_wald(monkeypatch) -> None:
    def fail(*args, **kwargs):
        raise NumericalError("forced score failure")

    monkeypatch.setattr(score_module, "_invert_score", fail)
    with pytest.raises(NumericalError, match="forced score failure"):
        ci_score_rr(12, 5, 8, 10, design=COHORT)


@pytest.mark.parametrize(
    "table",
    [(10**12 - 1, 1, 10**12, 0), (10**12 - 2, 2, 10**12 - 1, 1)],
)
@pytest.mark.parametrize("reverse", [False, True])
@pytest.mark.parametrize("alpha", [0.05, 0.99, 0.999999999])
def test_near_all_event_score_limits(table, reverse, alpha) -> None:
    if reverse:
        table = (*table[2:], *table[:2])
    with localcontext() as context:
        context.prec = 75
        a, b, c, d = map(Decimal, table)
        n1, n0 = a + b, c + d
        estimate = a * n0 / (c * n1)
        critical = (
            _SQUARED_CRITICAL[alpha].sqrt()
            if alpha in _SQUARED_CRITICAL
            else Decimal(
                "0.00000000125331410186935571783704048030257842709614525568613"
            )
        )

        def reference_score(ratio: Decimal) -> Decimal:
            # Direct likelihood quadratic at high precision.
            A = ratio * (n1 + n0)
            B = ratio * (n1 + c) + a + n0
            p0 = (B - (B * B - 4 * A * (a + c)).sqrt()) / (2 * A)
            p1 = ratio * p0
            variance = p1 * (1 - p1) / n1 + ratio**2 * p0 * (1 - p0) / n0
            return (a / n1 - ratio * c / n0) / variance.sqrt()

        roots = []
        for target in (critical, -critical):
            left, right = estimate / 2, estimate * 2
            for _ in range(200):
                middle = (left + right) / 2
                if reference_score(middle) > target:
                    left = middle
                else:
                    right = middle
            roots.append((left + right) / 2)

        lower, upper = ci_score_rr(*table, alpha, design=COHORT)
        assert lower < upper
        for actual, root in zip((lower, upper), roots):
            assert abs(Decimal.from_float(actual) - root) <= 2 * Decimal.from_float(
                math.ulp(actual)
            )
        if float(roots[0]) == float(roots[1]):
            assert (
                Decimal.from_float(lower)
                <= roots[0]
                < roots[1]
                <= Decimal.from_float(upper)
            )
            assert math.nextafter(lower, math.inf) == upper


def test_all_event_score_limits_remain_distinct_below_one_ulp() -> None:
    assert ci_score_rr(10**12, 0, 10**12, 0, 0.999999999, design=COHORT) == (
        math.nextafter(1.0, 0.0),
        math.nextafter(1.0, math.inf),
    )


@pytest.mark.parametrize(
    ("table", "limits"),
    [
        (
            (933, 980, 13288, 77703881847),
            ("0x1.20e60911acb4bp+21", "0x1.9a41dab1853b8p+21"),
        ),
        (
            (13288, 77703881847, 933, 980),
            ("0x1.3f7cc30e2a501p-22", "0x1.c5b20ff484509p-22"),
        ),
    ],
)
def test_score_limits_for_highly_imbalanced_groups(table, limits) -> None:
    # 85-digit likelihood-quadratic inversion, with exact binary64 alpha.
    observed = ci_score_rr(*table, 2e-12, design=COHORT)
    for actual, expected in zip(observed, map(float.fromhex, limits)):
        assert abs(actual - expected) <= 4 * math.ulp(expected)


@pytest.mark.parametrize("design", (COHORT, Design.CROSS_SECTIONAL))
@pytest.mark.parametrize(
    ("table", "expected"),
    [
        (
            (10**12, 1, 10**12, 10**12),
            (1.9999999999979998, 1.999999999998),
        ),
        (
            (10**12, 10**4, 10**12, 10**12),
            (1.9999999800000001, 1.9999999800000003),
        ),
        (
            (10**12, 10**12, 10**12, 1),
            (0.5000000000004999, 0.5000000000005),
        ),
        (
            (10**12, 10**12, 10**12, 10**4),
            (0.500000005, 0.5000000050000001),
        ),
    ],
)
def test_score_brackets_below_one_ulp(table, expected, design) -> None:
    # Direct 100-digit inversion of the defining equation, rounded outwards.
    a, b, c, d = table
    lo, hi = ci_score_rr(*table, 0.999999999998, design=design)
    assert (lo, hi) == expected
    assert math.nextafter(lo, math.inf) == hi
    centre = Fraction(a * (c + d), c * (a + b))
    assert lo < centre < hi


def test_exact_score_comparison_preserves_sign_and_equality() -> None:
    # Under r=1, the common restricted risk is 1/2. With two groups
    # of size two, complete separation has a signed score of exactly 2.
    compare = score_module._exact_score_comparison
    for target, expected in ((2.0, 0), (1.0, 1), (3.0, -1), (-2.0, 1)):
        assert compare(2, 0, 0, 2, 1.0, target) == expected
        assert compare(0, 2, 2, 0, 1.0, -target) == -expected
    for r, sign in ((math.nextafter(1.0, 0), 1), (math.nextafter(1.0, 2), -1)):
        assert compare(1, 1, 1, 1, r, 0.0) == sign


def test_score_interval_checks_exact_centre_independently(monkeypatch) -> None:
    # Return the two bad endpoints around a rounded estimate that appears valid.
    monkeypatch.setattr(
        score_module,
        "_invert_score",
        lambda *args, side: 1.999999999998 if side == "lower" else 1.9999999999980003,
    )
    with pytest.raises(NumericalError, match="exact sample ratio"):
        ci_score_rr(10**12, 1, 10**12, 10**12, 0.999999999998, design=COHORT)


@pytest.mark.parametrize("design", (COHORT, Design.CROSS_SECTIONAL))
@pytest.mark.parametrize("swap", (False, True))
def test_score_policy_preserves_point_at_binary64_spacing(design, swap) -> None:
    table = tuple(value * 10**10 for value in (6, 11, 5, 22))
    a, b, c, d = table[2:] + table[:2] if swap else table
    exact = Fraction(a * (c + d), c * (a + b))
    point = (a / (a + b)) / (c / (c + d))
    usual = compute_rr_with_policy(a, b, c, d, design=design)
    alpha = 0.999999999998
    narrow = compute_rr_with_policy(a, b, c, d, design=design, alpha=alpha)
    assert usual.point == narrow.point == point
    assert usual.lower <= narrow.lower <= exact <= narrow.upper <= usual.upper
    assert (narrow.lower, narrow.upper) == ci_score_rr(a, b, c, d, alpha, design=design)
    if not swap:
        # The two high-precision roots fit between these adjacent floats.
        assert narrow.lower == 1.9058823529411764
        assert narrow.upper == math.nextafter(1.9058823529411766, math.inf)
