"""Executable checks of the source expressions at the exact proof boundaries."""

from fractions import Fraction
from math import comb, prod

import pytest

from exactcis import Design
from exactcis._unconditional import global_hull as hull
from tests.unconditional import _oracle


def _curve(row, value):
    degree = len(row) - 1
    return sum(
        control * comb(degree, i) * value**i * (1 - value) ** (degree - i)
        for i, control in enumerate(row)
    )


def _basis_scale(degree):
    return prod(comb(degree, i) for i in range(degree + 1))


@pytest.mark.parametrize("table", [(1, 0, 0, 1), (1, 1, 1, 2), (0, 4, 2, 2)])
@pytest.mark.parametrize("direction", ["greater", "less"])
def test_exact_upper_objective_matches_compact_probability(table, direction):
    alpha = Fraction(1, 10)
    level = alpha / 2
    a, b, c, d = table
    n1, n0 = a + b, c + d
    model = hull._Model(table, Design.COHORT_BINOMIAL, alpha, hull.Limits())
    for path in ("", "01", "110"):
        rows = model.upper_objective(path, direction)
        upper_mask = tuple(
            outcome
            for outcome, comparison in zip(model.outcomes, model.comparisons[direction])
            if not hull._strict_negative(
                tuple(-v for v in hull._restrict(comparison, path, model.work)), path
            )
        )
        lo, hi = hull._interval(path, 40)
        for u in (Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)):
            s = lo + (hi - lo) * u
            if s in (0, 1):
                continue
            psi = s / (1 - s)
            ideal = _oracle.rejection_mask(n1, n0, (a, c), psi, direction)
            assert set(ideal) <= set(upper_mask)
            effect_scale = _basis_scale(n1) * 2 ** (n1 * len(path))
            nuisance_scale = _basis_scale(n1 + n0)
            for qpath in ("", "01"):
                qlo, qhi = hull._interval(qpath, 10)
                restricted = [hull._restrict(row, qpath, model.work) for row in rows]
                scale = effect_scale * nuisance_scale * 2 ** ((n1 + n0) * len(qpath))
                for v in (Fraction(0), Fraction(2, 5), Fraction(1)):
                    q = qlo + (qhi - qlo) * v
                    actual = _curve([_curve(row, v) for row in restricted], u)
                    p = _oracle.mask_probability(n1, n0, upper_mask, psi, q)
                    z = (1 - s) * (1 - q) + s * q
                    assert actual == scale * z**n1 * level.denominator * (p - level)
