"""Global hull replay controls for the standard-library engine."""

from __future__ import annotations

import json
import math
from dataclasses import replace
from decimal import Decimal, localcontext
from fractions import Fraction

import pytest

from exactcis import Design, NumericalError, exact_ci_boschloo
from exactcis._capability import _BOSCHLOO_ENDPOINT_EXCESS
from exactcis._unconditional import global_hull
from tests.unconditional import _algebraic, _oracle, _replay

_DESIGN = Design.COHORT_BINOMIAL
_ALPHA = Fraction(1, 10)
_TOLERANCE = _BOSCHLOO_ENDPOINT_EXCESS
_TRIAL = (1, 0, 0, 1)


@pytest.mark.parametrize("table", [(0, 1, 0, 1), (1, 0, 1, 0)])
def test_neutral_observation_certifies_full_domain(table: tuple[int, int, int, int]):
    cert = global_hull.construct(table, _DESIGN, _ALPHA, Fraction(0))
    checked = global_hull.replay(table, _DESIGN, _ALPHA, Fraction(0), cert)
    assert checked.kind == "full"
    assert global_hull.outward_binary64(checked, Fraction(0)) == (0.0, math.inf)


@pytest.mark.parametrize("swapped", [False, True])
def test_one_trial_hull_contains_analytic_endpoint_within_beta_budget(swapped: bool):
    table = (0, 1, 1, 0) if swapped else _TRIAL
    cert = global_hull.construct(table, _DESIGN, _ALPHA, _TOLERANCE)
    checked = global_hull.replay(table, _DESIGN, _ALPHA, _TOLERANCE, cert)
    lo, hi = global_hull.outward_binary64(checked, _TOLERANCE)
    assert checked.kind == "hull"
    with localcontext() as decimal:
        decimal.prec = 70
        # For (1,0),(0,1), the one-trial supremum for the rejecting side is
        # beta / (1 + sqrt(beta))^2. Group exchange reciprocates beta.
        root = Decimal("0.05").sqrt()
        beta = (root / (1 - root)) ** 2
        if swapped:
            assert lo == 0.0
            assert 0 <= Decimal.from_float(hi) - 1 / beta <= Decimal("0.001")
        else:
            assert hi == math.inf
            assert 0 <= beta - Decimal.from_float(lo) <= Decimal("0.001")


def _check_against_isolator(event, value, side, tolerance):
    left, right = map(_replay.rational, event["isolator"])
    if left == right == 0:
        assert value == 0.0
        return
    if left == right == 1:
        assert value == math.inf
        return
    rounded = Fraction.from_float(value)
    work = _algebraic.Work()
    root = _algebraic.Root(tuple(map(int, event["polynomial"])), left, right).verify(
        work
    )
    for _ in range(64):
        if root.right < 1:
            lo = root.left / (1 - root.left)
            hi = root.right / (1 - root.right)
            if side == 0 and rounded <= lo and hi - rounded <= tolerance:
                return
            if side == 1 and rounded >= hi and rounded - lo <= tolerance:
                return
        root = _algebraic.refine(root, work)
    pytest.fail("packaged endpoint did not contain the independent ideal endpoint")


def test_packaged_hull_matches_all_independent_topology_fixtures() -> None:
    packet = json.loads(
        (_replay.FIXTURE_DIRECTORY / "boschloo_topology_v4.json").read_bytes()
    )
    fixtures = [row for row in packet["records"] if row["inputs"]["kind"] == "topology"]
    assert len(fixtures) == 17
    assert any(len(row["derived"]["components"]) > 1 for row in fixtures)
    tolerance = _TOLERANCE
    for fixture in fixtures:
        inputs, expected = fixture["inputs"], fixture["derived"]
        a, c = inputs["observed"]
        table = (a, inputs["n1"] - a, c, inputs["n0"] - c)
        level = inputs["level"]
        if level["kind"] == "public_alpha":
            alpha = Fraction.from_float(float.fromhex(level["hex"]))
        else:
            alpha = 2 * _replay.rational(level["value"])

        checked = global_hull.certified_hull(table, _DESIGN, alpha, tolerance)
        if expected["empty"]:
            assert checked.kind == "empty"
            continue
        if expected["full"]:
            assert checked.kind == "full"
        endpoints = global_hull.outward_binary64(checked, tolerance)
        hull = expected["ideal_hull"]
        for side, event_key in enumerate(("lower_event", "upper_event")):
            _check_against_isolator(
                expected["events"][hull[event_key]], endpoints[side], side, tolerance
            )


def test_hull_has_two_finite_endpoints_for_balanced_table() -> None:
    table = (1, 1, 1, 1)
    cert = global_hull.construct(table, _DESIGN, _ALPHA, _TOLERANCE)
    hull = global_hull.replay(table, _DESIGN, _ALPHA, _TOLERANCE, cert)
    lo, hi = global_hull.outward_binary64(hull, _TOLERANCE)
    assert 0 < lo < 1 < hi < math.inf
    assert lo <= 1 / hi


@pytest.mark.parametrize(
    ("table", "alpha", "odds", "q"),
    [
        ((0, 3, 2, 1), 0.05, Fraction("3.194"), Fraction(45, 128)),
        ((2, 2, 1, 0), 0.10, Fraction("14.391"), Fraction(7, 64)),
    ],
)
def test_nuisance_refinement_recovers_previously_refused_hulls(
    table: tuple[int, int, int, int], alpha: float, odds: Fraction, q: Fraction
) -> None:
    a, b, c, d = table
    n1, n0 = a + b, c + d
    level = Fraction.from_float(alpha) / 2
    # Independent product-binomial witnesses place this OR in the ideal set.
    # The all-failure outcome gives the greater-side witness at q = 0.
    greater = _oracle.rejection_mask(n1, n0, (a, c), odds, "greater")
    less = _oracle.rejection_mask(n1, n0, (a, c), odds, "less")
    assert _oracle.mask_probability(n1, n0, greater, odds, Fraction(0)) >= level
    assert _oracle.mask_probability(n1, n0, less, odds, q) >= level
    lower, upper = exact_ci_boschloo(*table, alpha, design=_DESIGN)
    assert lower == 0.0
    assert 0 <= Fraction.from_float(upper) - odds <= _TOLERANCE


def test_replay_rejects_incomplete_partitions_and_changed_witnesses() -> None:
    cert = global_hull.construct(_TRIAL, _DESIGN, _ALPHA, _TOLERANCE)
    rejection = next(cell for cell in cert.cells if cell.rejection is not None)
    assert rejection.rejection is not None
    broken = replace(rejection, rejection=replace(rejection.rejection, cover=()))
    variants = (
        replace(cert, cells=cert.cells[1:]),
        replace(cert, anchors=(Fraction(1, 1000),)),
        replace(cert, cells=tuple(broken if c == rejection else c for c in cert.cells)),
        replace(cert, cells=(global_hull.Cell("", rejection.rejection),)),
        replace(cert, full=True),
    )
    for candidate in variants:
        with pytest.raises(NumericalError) as invalid:
            global_hull.replay(_TRIAL, _DESIGN, _ALPHA, _TOLERANCE, candidate)
        assert invalid.value.diagnostics["kind"] == "invalid_certificate"


def test_exhausted_refinement_carries_no_statistical_result() -> None:
    with pytest.raises(NumericalError) as refusal:
        global_hull.construct(
            _TRIAL,
            _DESIGN,
            _ALPHA,
            _TOLERANCE,
            limits=global_hull.Limits(effect_depth=0, cells=1),
        )
    assert refusal.value.diagnostics["kind"] == "resource_exhausted"
    assert refusal.value.diagnostics["limit"] == "effect_partition"


def test_binary64_rounding_is_outward_and_spends_the_same_excess_budget() -> None:
    endpoints = (Fraction(1, 4), Fraction(1, 4))
    hull = global_hull.Hull("hull", endpoints, endpoints)
    lo, hi = global_hull.outward_binary64(hull, Fraction(1, 10**15))
    assert Fraction.from_float(lo) <= Fraction(1, 3) <= Fraction.from_float(hi)
    with pytest.raises(NumericalError, match="excess"):
        global_hull.outward_binary64(hull, Fraction(0))


def test_construction_and_replay_share_one_arithmetic_budget() -> None:
    limits = global_hull.Limits()
    model = global_hull._Model(_TRIAL, _DESIGN, _ALPHA, limits)
    candidate = global_hull._construct(model, _TOLERANCE)
    construction_cap = replace(
        limits, arithmetic=replace(limits.arithmetic, work=model.work.used)
    )
    assert (
        global_hull.construct(
            _TRIAL, _DESIGN, _ALPHA, _TOLERANCE, limits=construction_cap
        )
        == candidate
    )
    with pytest.raises(NumericalError) as refusal:
        global_hull.certified_hull(
            _TRIAL, _DESIGN, _ALPHA, _TOLERANCE, limits=construction_cap
        )
    assert refusal.value.diagnostics["kind"] == "resource_exhausted"
    assert refusal.value.diagnostics["limit"] == "work"
    assert global_hull.certified_hull(
        _TRIAL, _DESIGN, _ALPHA, _TOLERANCE
    ) == global_hull.replay(_TRIAL, _DESIGN, _ALPHA, _TOLERANCE, candidate)
