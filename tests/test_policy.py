"""Design-aware policy and public result contracts."""

from __future__ import annotations

import math

import pytest

from exactcis.estimands import Design, Estimand
from exactcis.estimation import compute_or_with_policy, compute_rr_with_policy
from exactcis.exceptions import (
    DesignError,
    NonIdentifiableError,
    UnsupportedMethodError,
    ValidationError,
)
from exactcis.results import InferenceResult


@pytest.mark.parametrize("method", ("conditional", "midp", "minlike", "blaker"))
def test_fixed_margin_policy_routes_only_named_exact_method(method) -> None:
    result = compute_or_with_policy(
        12,
        5,
        8,
        10,
        design=Design.CASE_CONTROL_FIXED_MARGIN,
        method=method,
    )
    assert isinstance(result, InferenceResult)
    assert result.method == method
    assert result.estimand is Estimand.OR
    assert result.lower <= result.point <= result.upper
    assert result.status == "stable"


@pytest.mark.parametrize("method", ("wald", "wald_haldane"))
@pytest.mark.parametrize("design", (Design.COHORT_BINOMIAL, Design.CROSS_SECTIONAL))
def test_product_binomial_or_policy(method, design) -> None:
    result = compute_or_with_policy(12, 5, 8, 10, design=design, method=method)
    assert result.design is design
    assert result.method == method
    assert result.lower <= result.point <= result.upper


@pytest.mark.parametrize("method", ("score_rr", "wald_rr"))
@pytest.mark.parametrize("design", (Design.COHORT_BINOMIAL, Design.CROSS_SECTIONAL))
def test_ratio_policy_names_risk_or_prevalence_design(method, design) -> None:
    result = compute_rr_with_policy(12, 5, 8, 10, design=design, method=method)
    assert result.design is design
    assert result.estimand is Estimand.RR
    assert result.method == method
    assert result.lower <= result.point <= result.upper


def test_policy_defaults_are_stable_registry_methods() -> None:
    assert (
        compute_or_with_policy(
            12, 5, 8, 10, design=Design.CASE_CONTROL_FIXED_MARGIN
        ).method
        == "conditional"
    )
    assert (
        compute_or_with_policy(12, 5, 8, 10, design=Design.COHORT_BINOMIAL).method
        == "wald"
    )
    assert (
        compute_rr_with_policy(12, 5, 8, 10, design=Design.COHORT_BINOMIAL).method
        == "score_rr"
    )


def test_policy_refuses_unknown_wrong_design_and_nonidentifiable_routes() -> None:
    with pytest.raises(UnsupportedMethodError, match="available methods"):
        compute_or_with_policy(
            12,
            5,
            8,
            10,
            design=Design.CASE_CONTROL_FIXED_MARGIN,
            method="wald",
        )
    with pytest.raises(DesignError, match="not shipped"):
        compute_rr_with_policy(12, 5, 8, 10, design=Design.CASE_CONTROL_FIXED_MARGIN)
    with pytest.raises(DesignError, match="stratified data"):
        compute_or_with_policy(12, 5, 8, 10, design=Design.STRATIFIED_CASE_CONTROL)
    with pytest.raises(NonIdentifiableError, match="singleton support"):
        compute_or_with_policy(0, 0, 5, 5, design=Design.CASE_CONTROL_FIXED_MARGIN)
    with pytest.raises(NonIdentifiableError, match="both observed risks"):
        compute_rr_with_policy(0, 10, 0, 10, design=Design.COHORT_BINOMIAL)


def test_policy_preserves_structural_infinite_point_and_interval() -> None:
    result = compute_rr_with_policy(5, 15, 0, 10, design=Design.COHORT_BINOMIAL)
    assert math.isinf(result.point)
    assert math.isinf(result.upper)


def test_fixed_margin_policy_preserves_validation_and_dispatch_order() -> None:
    """Optimization must not reorder alpha, registry, and table validation."""
    with pytest.raises(ValidationError, match="alpha"):
        compute_or_with_policy(
            -1,
            2,
            3,
            4,
            alpha=0.0,
            design=Design.CASE_CONTROL_FIXED_MARGIN,
            method="unknown",
        )
    with pytest.raises(UnsupportedMethodError, match="available methods"):
        compute_or_with_policy(
            -1,
            2,
            3,
            4,
            design=Design.CASE_CONTROL_FIXED_MARGIN,
            method="unknown",
        )
    with pytest.raises(ValidationError, match="counts"):
        compute_or_with_policy(
            -1,
            2,
            3,
            4,
            design=Design.CASE_CONTROL_FIXED_MARGIN,
            method="conditional",
        )


@pytest.mark.parametrize("table", [(0, 3, 0, 4), (3, 0, 4, 0)])
def test_empty_column_interval_and_point_estimate_contracts(table) -> None:
    import exactcis as x

    fixed = Design.CASE_CONTROL_FIXED_MARGIN
    for key in ("conditional", "midp", "minlike", "blaker"):
        direct = getattr(x, "exact_ci_" + key)
        assert direct(*table, design=fixed) == (0, math.inf)
        with pytest.raises(NonIdentifiableError):
            compute_or_with_policy(*table, design=fixed, method=key)
    for design in (Design.COHORT_BINOMIAL, Design.CROSS_SECTIONAL):
        assert x.exact_ci_boschloo(*table, 0.05, design=design) == (0, math.inf)
        for direct in (x.ci_wald, x.ci_wald_haldane):
            with pytest.raises(NonIdentifiableError):
                direct(*table, design=design)
        for key in ("wald", "wald_haldane", "boschloo"):
            with pytest.raises(NonIdentifiableError):
                compute_or_with_policy(*table, design=design, method=key)
