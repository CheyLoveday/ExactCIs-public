"""Prespecified independent-strata Mantel-Haenszel checks."""

from __future__ import annotations

import math
from statistics import NormalDist

import pytest

from exactcis.estimands import Design
from exactcis.estimation import compute_pooled_or
from exactcis.exceptions import (
    DesignError,
    NonIdentifiableError,
    NumericalError,
    ValidationError,
)
from exactcis.results import PooledORResult
from tests.conftest import load_reference


@pytest.mark.parametrize("case", load_reference("statsmodels_pooled.json")["cases"])
@pytest.mark.parametrize(
    "design", (Design.STRATIFIED_CASE_CONTROL, Design.STRATIFIED_COHORT)
)
def test_pooled_result_matches_statsmodels_reference(case, design) -> None:
    result = compute_pooled_or(case["strata"], design=design)
    assert isinstance(result, PooledORResult)
    assert result.point == pytest.approx(case["point"], rel=2e-12)
    assert (result.lower, result.upper) == pytest.approx(case["interval"], rel=2e-12)
    assert result.lower <= result.point <= result.upper
    assert result.strata == len(case["strata"])


def test_pooled_high_alpha_interval_nests_without_profile_search_sentinels() -> None:
    strata = [(10, 20, 5, 25), (8, 22, 4, 26)]
    results = [
        compute_pooled_or(
            strata,
            design=Design.STRATIFIED_CASE_CONTROL,
            alpha=alpha,
        )
        for alpha in (0.05, 0.50, 0.90)
    ]

    point = results[0].point
    assert all(result.point == pytest.approx(point) for result in results[1:])
    for result in results:
        assert 0.0 < result.lower < point < result.upper < math.inf
        assert not math.isclose(result.lower, math.exp(-30.0), abs_tol=1e-15)
        assert not math.isclose(result.upper, math.exp(30.0), rel_tol=1e-15)

    widest, middle, narrowest = results
    assert widest.lower < middle.lower < narrowest.lower < point
    assert point < narrowest.upper < middle.upper < widest.upper
    assert all(result.method == "mantel_haenszel" for result in results)
    assert all("Mantel-Haenszel" in result.construction for result in results)


def test_pooled_row_or_column_swap_reciprocates_result() -> None:
    strata = [(12, 5, 8, 10), (8, 2, 15, 20)]
    result = compute_pooled_or(strata, design=Design.STRATIFIED_CASE_CONTROL)
    for swapped in (
        [(c, d, a, b) for a, b, c, d in strata],
        [(b, a, d, c) for a, b, c, d in strata],
    ):
        transformed = compute_pooled_or(swapped, design=Design.STRATIFIED_CASE_CONTROL)
        assert result.point == pytest.approx(1 / transformed.point, rel=2e-14)
        assert result.lower == pytest.approx(1 / transformed.upper, rel=2e-14)
        assert result.upper == pytest.approx(1 / transformed.lower, rel=2e-14)


def test_pooled_boundary_and_input_failures_are_explicit() -> None:
    with pytest.raises(NonIdentifiableError, match="cross-products"):
        compute_pooled_or([(0, 5, 5, 10)], design=Design.STRATIFIED_CASE_CONTROL)
    with pytest.raises(ValidationError, match="no observations"):
        compute_pooled_or([(0, 0, 0, 0)], design=Design.STRATIFIED_CASE_CONTROL)
    with pytest.raises(ValidationError, match="at least one stratum"):
        compute_pooled_or([], design=Design.STRATIFIED_CASE_CONTROL)
    with pytest.raises(DesignError, match="requires"):
        compute_pooled_or([(12, 5, 8, 10)], design=Design.COHORT_BINOMIAL)
    with pytest.raises(ValidationError, match="alpha"):
        compute_pooled_or(
            [(12, 5, 8, 10)],
            design=Design.STRATIFIED_CASE_CONTROL,
            alpha=math.nan,
        )


def test_generator_of_strata_is_materialized_once() -> None:
    strata = ((value, 5, 8, 10) for value in (12, 13))
    result = compute_pooled_or(strata, design=Design.STRATIFIED_CASE_CONTROL)
    assert result.strata == 2


@pytest.mark.parametrize(
    "design", (Design.STRATIFIED_CASE_CONTROL, Design.STRATIFIED_COHORT)
)
@pytest.mark.parametrize(
    ("stratum", "expected"),
    [
        (
            (10**12, 10**11, 10**11, 10**12),
            (99.99999999999999, 100.0, 100.00000000000001),
        ),
        (
            (10**11, 10**12, 10**12, 10**11),
            (0.009999999999999998, 0.01, 0.010000000000000002),
        ),
    ],
)
def test_pooled_sub_ulp_width_encloses_point(stratum, expected, design) -> None:
    result = compute_pooled_or([stratum], alpha=0.999999999998, design=design)
    assert (result.lower, result.point, result.upper) == expected


def test_pooled_extreme_alpha_matches_small_tail_reference() -> None:
    result = compute_pooled_or(
        [(1, 1, 1, 1)], alpha=1.00001e-12, design=Design.STRATIFIED_COHORT
    )
    upper = 1561271.2382617237
    assert result.upper == pytest.approx(upper, rel=1e-12)
    assert result.lower == pytest.approx(1.0 / upper, rel=1e-12)


def test_pooled_narrow_interval_preserves_strata_and_reciprocity() -> None:
    from fractions import Fraction

    strata = [
        (10**12, 10**11, 10**11, 10**12),
        (10**11, 10**12, 10**10, 10**12),
        (10**12, 0, 0, 10**12),
    ]
    ad = sum(Fraction(a * d, sum((a, b, c, d))) for a, b, c, d in strata)
    bc = sum(Fraction(b * c, sum((a, b, c, d))) for a, b, c, d in strata)
    kwargs = dict(alpha=0.999999999998, design=Design.STRATIFIED_COHORT)
    result = compute_pooled_or(strata, **kwargs)
    assert result == compute_pooled_or(reversed(strata), **kwargs)
    assert result.lower <= result.point <= result.upper
    assert result.lower < ad / bc < result.upper
    reversed_groups = compute_pooled_or(
        [(c, d, a, b) for a, b, c, d in strata], **kwargs
    )
    assert reversed_groups.lower < bc / ad < reversed_groups.upper


@pytest.mark.parametrize("swap", (False, True))
def test_pooled_intervals_nest_at_narrow_width_switch(swap) -> None:
    table = (10**12, 10**11, 10**11, 10**12)
    if swap:
        table = table[2:] + table[:2]
    wide, narrow = [
        compute_pooled_or([table], design=Design.STRATIFIED_COHORT, alpha=alpha)
        for alpha in (0.9999998452862565, 0.9999998452862566)
    ]
    assert wide.lower <= narrow.lower < narrow.upper <= wide.upper


@pytest.mark.parametrize(
    "design", (Design.STRATIFIED_CASE_CONTROL, Design.STRATIFIED_COHORT)
)
def test_pooled_overflow_raises_numerical_error(design) -> None:
    def symmetric_strata(n):
        return [(1, n, 0, 1), (0, 1, 1, n)]

    ordinary = compute_pooled_or(symmetric_strata(100_000), design=design)
    # For this pair, the exact point is 1 and the log-OR variance is n + 2.
    expected = math.exp(NormalDist().inv_cdf(0.975) * math.sqrt(100_002))
    assert ordinary.point == 1.0
    assert ordinary.lower == pytest.approx(1 / expected, rel=2e-12, abs=0)
    assert ordinary.upper == pytest.approx(expected, rel=2e-12)
    with pytest.raises(NumericalError, match="finite") as err:
        compute_pooled_or(symmetric_strata(1_000_000), design=design)
    assert (err.value.method, err.value.side) == ("mantel_haenszel", "upper")
    assert isinstance(err.value.__cause__, OverflowError)
