"""Installed API checks for the rational-cell Boschloo hull."""

import math
from fractions import Fraction

import pytest

from exactcis import (
    Design,
    DesignError,
    EmptyConfidenceSetError,
    NonIdentifiableError,
    NumericalError,
    ValidationError,
    compute_or_with_policy,
    exact_ci_boschloo,
)
from exactcis._unconditional.global_hull import Hull
from exactcis.inference.odds_ratio import boschloo

_COHORT = Design.COHORT_BINOMIAL


@pytest.mark.parametrize("table", [(0, 8, 0, 9), (8, 0, 9, 0)])
def test_neutral_raw_hull_and_unidentified_point(table):
    assert exact_ci_boschloo(*table, 0.05, design=_COHORT) == (0.0, math.inf)
    with pytest.raises(NonIdentifiableError):
        compute_or_with_policy(*table, design=_COHORT, method="boschloo")


def test_undefined_input_and_refusal_remain_distinct():
    with pytest.raises(DesignError):
        exact_ci_boschloo(1, 0, 0, 1, 0.05, design=Design.CASE_CONTROL_FIXED_MARGIN)
    with pytest.raises(ValidationError):
        exact_ci_boschloo(0, 0, 0, 1, 0.05, design=_COHORT)
    with pytest.raises(ValidationError):
        exact_ci_boschloo(1, 0, 0, 1, 0.0, design=_COHORT)
    with pytest.raises(NumericalError) as refusal:
        compute_or_with_policy(
            0, 1, 1, 0, alpha=0.0001, design=_COHORT, method="boschloo"
        )
    assert refusal.value.diagnostics["limit"] == "effect_partition"
    assert refusal.value.diagnostics["hull_endpoint_excess_tolerance"] == "1/1000"


def test_public_boundary_consumes_exact_binary64_alpha(monkeypatch):
    def empty(table, design, alpha, tolerance, *, limits):
        assert table == (1, 0, 0, 1)
        assert design is _COHORT
        assert alpha == Fraction.from_float(0.05) != Fraction(1, 20)
        assert tolerance == Fraction(1, 1000)
        assert limits.arithmetic.work == 8_000_000
        return Hull("empty", None, None)

    monkeypatch.setattr(boschloo.global_hull, "certified_hull", empty)
    with pytest.raises(EmptyConfidenceSetError):
        exact_ci_boschloo(1, 0, 0, 1, 0.05, design=_COHORT)


@pytest.mark.parametrize(
    "alpha", [math.nextafter(0.5, 0.0), 0.5, math.nextafter(0.5, 1.0)]
)
def test_public_reciprocal_endpoints_near_one(alpha):
    lo, hi = exact_ci_boschloo(1, 0, 0, 1, alpha, design=_COHORT)
    reverse_lo, reverse_hi = exact_ci_boschloo(0, 1, 1, 0, alpha, design=_COHORT)
    assert 0.999 <= lo <= 1.0 and hi == math.inf
    assert reverse_lo == 0.0 and 1.0 <= reverse_hi <= 1.001
