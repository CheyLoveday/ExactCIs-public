"""Executable checks of the source expressions at the exact proof boundaries."""

import json
from dataclasses import asdict
from fractions import Fraction
from math import comb, prod

import pytest

from exactcis import Design, exact_ci_boschloo
from exactcis._unconditional import global_hull as hull
from tests.unconditional import _cell_lanes, _oracle, _replay, _tensor_reference


def _curve(row, value):
    degree = len(row) - 1
    return sum(
        control * comb(degree, i) * value**i * (1 - value) ** (degree - i)
        for i, control in enumerate(row)
    )


def _basis_scale(degree):
    return prod(comb(degree, i) for i in range(degree + 1))


def _dyadic_interval(path):
    denominator = 2 ** len(path)
    index = int(path or "0", 2)
    return Fraction(index, denominator), Fraction(index + 1, denominator)


def test_runtime_rejection_trace_matches_independent_bernstein_controls():
    table = (1, 0, 0, 2)
    design = Design.COHORT_BINOMIAL
    alpha = Fraction.from_float(0.1)
    tolerance = Fraction(1, 1000)
    n1, n0 = 1, 2
    degree = n1, n1 + n0
    level = alpha / 2
    certificate = hull.construct(table, design, alpha, tolerance)
    model = hull._Model(table, design, alpha, hull.Limits())
    scale = level.denominator * _basis_scale(n1) * _basis_scale(n1 + n0)
    checked_split_cover = False

    for cell in certificate.cells:
        lo, hi = _dyadic_interval(cell.path)
        rejection = cell.rejection
        if rejection is None or lo == 0 or hi == 1:
            continue
        # Rebuild the closed-cell mask and restricted objective from power
        # coefficients, independently of the runtime integer transforms.
        direction = rejection.direction
        family = _cell_lanes.comparisons(n1, n0, (1, 0), direction)
        _, mask = _cell_lanes.bands(n1, n0, family, (lo, hi), direction)
        objective = _tensor_reference.objective(n1, n0, mask, level)
        rows = model.upper_objective(cell.path, direction)
        cursor = Fraction(0)
        for path in rejection.cover:
            qlo, qhi = _dyadic_interval(path)
            assert qlo == cursor
            cursor = qhi
            expected = _tensor_reference.controls(objective, degree, (lo, hi, qlo, qhi))
            leaf_scale = scale * 2 ** (n1 * len(cell.path) + (n1 + n0) * len(path))
            actual = tuple(hull._restrict(row, path, model.work) for row in rows)
            assert actual == tuple(
                tuple(value * leaf_scale for value in row) for row in expected
            )
            assert all(value <= 0 for row in expected for value in row)
            assert all(expected[i][j] < 0 for i in (0, -1) for j in (0, -1))
        assert cursor == 1
        checked_split_cover |= len(rejection.cover) > 1

    assert checked_split_cover
    checked = hull.replay(table, design, alpha, tolerance, certificate)
    assert checked.kind == "hull"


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


def test_rebuild_installed_production_traces() -> None:
    packet = json.loads(
        (_replay.FIXTURE_DIRECTORY / "production_trace_v1.json").read_text()
    )
    design = Design(packet["design"])
    alpha = float.fromhex(packet["alpha_hex"])
    exact_alpha = Fraction.from_float(alpha)
    tolerance = Fraction(packet["endpoint_excess"])
    assert exact_alpha == Fraction(packet["alpha_rational"])
    for record in packet["records"]:
        table = tuple(record["table"])
        certificate = hull.construct(table, design, exact_alpha, tolerance)
        bounds = hull.replay(table, design, exact_alpha, tolerance, certificate)
        assert (
            json.loads(json.dumps(asdict(certificate), default=str))
            == record["certificate"]
        )
        assert (
            json.loads(json.dumps(asdict(bounds), default=str)) == record["exact_hull"]
        )
        endpoints = exact_ci_boschloo(*table, alpha, design=design)
        assert [value.hex() for value in endpoints] == record["binary64"]
