"""Boschloo odds-ratio confidence hull for independent binomial groups."""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction

from exactcis._capability import _BOSCHLOO_ENDPOINT_EXCESS
from exactcis._unconditional import global_hull
from exactcis._validation import validate_alpha, validate_independent_groups
from exactcis.estimands import Design
from exactcis.exceptions import DesignError, EmptyConfidenceSetError, NumericalError

_LIMITS = global_hull.Limits()


def exact_ci_boschloo(
    a: int, b: int, c: int, d: int, alpha: float, *, design: Design
) -> tuple[float, float]:
    """Return the certified outward hull of the two-sided Boschloo OR set.

    Each directional test uses half the two-sided significance level. Finite
    endpoints have at most 0.001 OR units of outward excess, including float
    rounding. The resource-bounded search can raise NumericalError.
    """
    if design is not Design.COHORT_BINOMIAL and design is not Design.CROSS_SECTIONAL:
        raise DesignError("Boschloo OR requires an independent-binomial design")
    table = validate_independent_groups(a, b, c, d)
    exact_alpha = Fraction.from_float(validate_alpha(alpha))
    try:
        checked = global_hull.certified_hull(
            table, design, exact_alpha, _BOSCHLOO_ENDPOINT_EXCESS, limits=_LIMITS
        )
        if checked.kind == "empty":
            raise EmptyConfidenceSetError("the certified Boschloo set is empty")
        return global_hull.outward_binary64(checked, _BOSCHLOO_ENDPOINT_EXCESS)
    except NumericalError as error:
        error.diagnostics.setdefault("capability", asdict(_LIMITS))
        error.diagnostics["hull_endpoint_excess_tolerance"] = str(
            _BOSCHLOO_ENDPOINT_EXCESS
        )
        raise
