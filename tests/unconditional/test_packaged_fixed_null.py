"""Release-side fixed-null implementation against independent reference arithmetic."""

from __future__ import annotations

import itertools
import json
from dataclasses import replace
from fractions import Fraction

import pytest

from exactcis import Design, DesignError, NumericalError, ValidationError
from exactcis._unconditional import fixed_null
from tests.unconditional import _oracle, _polynomial, _replay


def test_fixed_null_matches_independent_u1_corpus() -> None:
    packet = _replay.FIXTURE_DIRECTORY / "qualification_v1.json"
    rows = json.loads(packet.read_bytes())["results"]
    assert len(rows) == 1440
    sturm_decisions = 0
    for row in rows:
        n1, n0 = row["n1"], row["n0"]
        a, c = row["observed"]
        effect = _replay.rational(row["effect"])
        alpha = _replay.rational(row["alpha"])
        direction = row["direction"]
        request = fixed_null.FixedNullRequest(
            (a, n1 - a, c, n0 - c), Design.COHORT_BINOMIAL, effect, alpha, direction
        )
        actual = fixed_null.decide(request)
        expected_mask = tuple(tuple(outcome) for outcome in row["mask"])
        assert actual.mask == expected_mask
        level = alpha / 2
        multiplier = level.denominator * effect.denominator**n1
        expected = _oracle.threshold_coefficients(n1, n0, expected_mask, effect, level)
        assert actual.threshold == tuple(value * multiplier for value in expected)
        assert actual.accepted == (row["projected_event"] == "accepted")
        assert fixed_null.replay(request, actual) == actual
        sturm_decisions += actual.basis == "sturm"
    assert sturm_decisions > 0


def test_signed_remainders_match_independent_squarefree_path() -> None:
    for coefficients in itertools.product((-1, 0, 1), repeat=5):
        work = fixed_null._Work(fixed_null.Limits(), "greater")
        actual, _, _ = fixed_null._signed_threshold(coefficients, work)
        assert actual == _polynomial.threshold_decision(coefficients), coefficients


@pytest.mark.parametrize(
    ("coefficients", "accepted"),
    [
        ((-1, 0, 4, 0, -4), True),  # -(2*q*q - 1)^2
        ((-2, 0, 4, 0, -4), False),
        ((-9, 96, -352, 512, -256), True),  # -(4*q - 1)^2 * (4*q - 3)^2
        ((0, -1), True),
        ((-1, 1), True),
    ],
)
def test_tangencies_and_closed_endpoint_acceptance(
    coefficients: fixed_null.Polynomial, accepted: bool
) -> None:
    work = fixed_null._Work(fixed_null.Limits(), "greater")
    value, _, _ = fixed_null._signed_threshold(coefficients, work)
    assert value is accepted


@pytest.mark.parametrize(
    "table", [(1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)]
)
def test_structural_endpoint_sides_are_inclusive(
    table: tuple[int, int, int, int],
) -> None:
    a, b, c, d = table
    for endpoint in fixed_null.Endpoint:
        pair = _oracle.structural_pair(a + b, c + d, (a, c), endpoint.value)
        for alpha in (Fraction(0), Fraction(1, 20)):
            for direction, value in zip(("greater", "less"), pair):
                result = fixed_null.decide(
                    fixed_null.FixedNullRequest(
                        table, Design.CROSS_SECTIONAL, endpoint, alpha, direction
                    )
                )
                assert result.accepted == (value >= alpha / 2)
                assert result.basis == "structural"


def test_decimal_decoding_is_a_caller_obligation() -> None:
    with pytest.raises(ValidationError, match="two-sided alpha"):
        fixed_null.FixedNullRequest(
            (1, 1, 1, 1), Design.COHORT_BINOMIAL, Fraction(1), 0.05, "greater"
        )
    with pytest.raises(DesignError):
        fixed_null.FixedNullRequest(
            (1, 1, 1, 1), "cohort_binomial", Fraction(1), Fraction(1, 20), "greater"
        )


@pytest.mark.parametrize(
    ("limits", "cap"),
    [
        (fixed_null.Limits(sample_states=8), "sample_states"),
        (fixed_null.Limits(degree=3), "degree"),
        (fixed_null.Limits(input_bits=2), "input_bits"),
        (fixed_null.Limits(coefficient_bits=1), "coefficient_bits"),
        (fixed_null.Limits(work=1), "work"),
    ],
)
def test_fixed_null_resource_refusal_has_no_decision(
    limits: fixed_null.Limits, cap: str
) -> None:
    request = fixed_null.FixedNullRequest(
        (1, 1, 1, 1), Design.COHORT_BINOMIAL, Fraction(1), Fraction(1, 20), "greater"
    )
    with pytest.raises(NumericalError) as refusal:
        fixed_null.decide(request, limits=limits)
    assert refusal.value.diagnostics["kind"] == "resource_exhausted"
    assert refusal.value.diagnostics["limit"] == cap
    assert refusal.value.side == "greater"


def test_fixed_null_replay_rejects_corruption() -> None:
    request = fixed_null.FixedNullRequest(
        (1, 0, 0, 1), Design.COHORT_BINOMIAL, Fraction(1), Fraction(1, 20), "greater"
    )
    original = fixed_null.decide(request)
    assert original.accepted
    for corrupt in (
        replace(original, accepted=False),
        replace(original, accepted=1),
        replace(original, mask=original.mask[:-1]),
        replace(original, threshold=original.threshold[:-1]),
    ):
        with pytest.raises(NumericalError) as refusal:
            fixed_null.replay(request, corrupt)
        assert refusal.value.diagnostics["kind"] == "invalid_certificate"
