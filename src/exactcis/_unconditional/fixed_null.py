"""Exact one-sided Boschloo OR decisions under independent binomial sampling.

The finite-null threshold is the original signed polynomial with its positive
denominators cleared. Inclusive acceptance is decided on the entire closed
nuisance domain. The types here are private inputs to confidence-set inversion.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from enum import Enum
from fractions import Fraction
from itertools import chain
from math import comb, gcd
from typing import Literal, NoReturn

from exactcis._validation import Table, validate_independent_groups
from exactcis.estimands import Design
from exactcis.exceptions import DesignError, NumericalError, ValidationError

Direction = Literal["greater", "less"]
Polynomial = tuple[int, ...]


class Endpoint(Enum):
    ZERO = "zero"
    INFINITY = "infinity"


@dataclass(frozen=True, slots=True)
class FixedNullRequest:
    table: Table
    design: Design
    effect: Fraction | Endpoint
    alpha: Fraction
    direction: Direction

    def __post_init__(self) -> None:
        if not isinstance(self.design, Design) or self.design not in (
            Design.COHORT_BINOMIAL,
            Design.CROSS_SECTIONAL,
        ):
            raise DesignError("Boschloo OR requires an independent-binomial design")
        object.__setattr__(self, "table", validate_independent_groups(*self.table))
        if self.direction not in ("greater", "less"):
            raise ValidationError("a Boschloo side must be greater or less")
        if not isinstance(self.alpha, Fraction) or not 0 <= self.alpha <= 1:
            raise ValidationError(
                "the exact two-sided alpha must be a Fraction in [0, 1]"
            )
        if not isinstance(self.effect, Endpoint) and (
            not isinstance(self.effect, Fraction) or self.effect <= 0
        ):
            raise ValidationError("a finite odds ratio must be a positive Fraction")


@dataclass(frozen=True, slots=True)
class Limits:
    """Bounded internal profile. Work counts exact integer arithmetic and gcds."""

    sample_states: int = 64
    degree: int = 12
    input_bits: int = 128
    coefficient_bits: int = 4096
    work: int = 50_000

    def __post_init__(self) -> None:
        if any(type(value) is not int or value < 0 for value in asdict(self).values()):
            raise ValueError("fixed-null limits must be nonnegative integers")


@dataclass(frozen=True, slots=True)
class Decision:
    accepted: bool
    basis: Literal["structural", "endpoint", "sturm"]
    mask: tuple[tuple[int, int], ...]
    threshold: Polynomial
    variations: tuple[int, int] | None
    work: int


class _Work:
    def __init__(
        self, limits: Limits, direction: Direction | None, *, stage: str = "fixed_null"
    ) -> None:
        self.limits = limits
        self.direction = direction
        self.stage = stage
        self.used = 0

    def refuse(self, limit: str, actual: int) -> NoReturn:
        raise NumericalError(
            f"Boschloo {self.stage} calculation exceeded {limit}",
            method="boschloo",
            side=self.direction,
            diagnostics={
                "kind": "resource_exhausted",
                "stage": self.stage,
                "limit": limit,
                "actual": actual,
                "limits": asdict(self.limits),
                "work_used": self.used,
            },
        )

    def charge(self) -> None:
        self.spend(1)

    def spend(self, amount: int) -> None:
        requested = self.used + amount
        if requested > self.limits.work:
            self.refuse("work", requested)
        self.used = requested

    def _coefficient(self, bound: int) -> None:
        if bound > self.limits.coefficient_bits:
            self.refuse("coefficient_bits", bound)

    def plus(self, left: int, right: int) -> int:
        self.charge()
        self._coefficient(max(left.bit_length(), right.bit_length()) + 1)
        return left + right

    def times(self, left: int, right: int) -> int:
        self.charge()
        self._coefficient(left.bit_length() + right.bit_length())
        return left * right

    def primitive(self, row: Polynomial) -> Polynomial:
        end = len(row)
        while end and row[end - 1] == 0:
            end -= 1
        content = 0
        for value in row[:end]:
            self.charge()
            content = gcd(content, value)
        if content <= 1:
            return row[:end]
        reduced = []
        for value in row[:end]:
            self.charge()
            reduced.append(value // content)
        return tuple(reduced)


def _powers(value: int, degree: int, work: _Work) -> tuple[int, ...]:
    result = [1]
    for _ in range(degree):
        result.append(work.times(result[-1], value))
    return tuple(result)


def _sample_weights(
    n1: int, n0: int, effect: Fraction, work: _Work
) -> tuple[tuple[int, ...], ...]:
    """Integer weights sharing the denominator effect.denominator ** n1."""
    powers_up = _powers(effect.numerator, n1, work)
    powers_down = _powers(effect.denominator, n1, work)
    second = tuple(comb(n0, i) for i in range(n0 + 1))
    rows = []
    for x in range(n1 + 1):
        scale = work.times(comb(n1, x), work.times(powers_up[x], powers_down[n1 - x]))
        rows.append(tuple(work.times(scale, value) for value in second))
    return tuple(rows)


def _weights_by_margin(
    weights: tuple[tuple[int, ...], ...], direction: Direction, work: _Work
) -> tuple[tuple[int, tuple[int, ...]], ...]:
    """One inclusive cumulative sum for each fixed total event margin."""
    n1, n0 = len(weights) - 1, len(weights[0]) - 1
    result = []
    for margin in range(n1 + n0 + 1):
        low, high = max(0, margin - n0), min(n1, margin)
        order = (
            range(high, low - 1, -1) if direction == "greater" else range(low, high + 1)
        )
        running = 0
        tails = [0] * (high - low + 1)
        for x in order:
            running = work.plus(running, weights[x][margin - x])
            tails[x - low] = running
        result.append((running, tuple(tails)))
    return tuple(result)


def _ordered_objective(
    table: Table, effect: Fraction, level: Fraction, direction: Direction, work: _Work
) -> tuple[tuple[tuple[int, int], ...], Polynomial]:
    a, b, c, d = table
    n1, n0 = a + b, c + d
    size = n1 + n0
    weights = _sample_weights(n1, n0, effect, work)
    margins = _weights_by_margin(weights, direction, work)
    observed_total, observed_tails = margins[a + c]
    observed_tail = observed_tails[a - max(0, a + c - n0)]

    selected: list[tuple[int, int]] = []
    mass = [0] * (size + 1)
    for x, row in enumerate(weights):
        for y, weight in enumerate(row):
            margin = x + y
            total, tails = margins[margin]
            tail = tails[x - max(0, margin - n0)]
            if work.times(tail, observed_total) <= work.times(observed_tail, total):
                selected.append((x, y))
                mass[margin] = work.plus(mass[margin], weight)

    # Each signed term is a coefficient of q^m (1-q)^(size-m).
    # Converting that basis to ordinary powers retains the signed objective.
    power = [0] * (size + 1)
    for margin, ((total, _), event_mass) in enumerate(zip(margins, mass)):
        coefficient = work.plus(
            work.times(level.denominator, event_mass),
            -work.times(level.numerator, total),
        )
        if coefficient:
            for j in range(size - margin + 1):
                value = work.times(coefficient, comb(size - margin, j))
                power[margin + j] = work.plus(
                    power[margin + j], -value if j % 2 else value
                )
    return tuple(selected), tuple(power)


def _negative_remainder(left: Polynomial, right: Polynomial, work: _Work) -> Polynomial:
    """Negative rational remainder up to multiplication by a positive constant."""
    divisor_lead = right[-1]
    scale = abs(divisor_lead)
    while left and len(left) >= len(right):
        shift = len(left) - len(right)
        lead = left[-1] if divisor_lead > 0 else -left[-1]
        scaled = [work.times(value, scale) for value in left[:-1]]
        for i, coefficient in enumerate(right[:-1], shift):
            scaled[i] = work.plus(scaled[i], -work.times(lead, coefficient))
        left = work.primitive(tuple(scaled))
    return tuple(-value for value in left)


def _at_one(poly: Polynomial, work: _Work) -> int:
    total = 0
    for coefficient in poly:
        total = work.plus(total, coefficient)
    return total


def _variations(signs: list[int]) -> int:
    nonzero = [value > 0 for value in signs if value != 0]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def _sturm_variations(
    polynomial: Polynomial, work: _Work
) -> tuple[tuple[int, int], Polynomial]:
    """Endpoint variations and the final nonzero Euclidean remainder."""
    previous = polynomial
    current = work.primitive(
        tuple(work.times(i, value) for i, value in enumerate(polynomial[1:], 1))
    )
    left = [previous[0]]
    right = [_at_one(previous, work)]
    while current:
        left.append(current[0])
        right.append(_at_one(current, work))
        previous, current = current, _negative_remainder(previous, current, work)
    return (_variations(left), _variations(right)), previous


def _exact_quotient(
    polynomial: Polynomial, divisor: Polynomial, work: _Work
) -> Polynomial:
    """Divide primitive integer polynomials, checking exact cancellation."""
    scratch = list(polynomial)
    quotient = [0] * (len(polynomial) - len(divisor) + 1)
    for shift in range(len(quotient) - 1, -1, -1):
        work.charge()
        coefficient, remainder = divmod(scratch[shift + len(divisor) - 1], divisor[-1])
        if remainder:
            break
        quotient[shift] = coefficient
        for i, value in enumerate(divisor, shift):
            scratch[i] = work.plus(scratch[i], -work.times(coefficient, value))
    if any(scratch):
        raise NumericalError(
            "Boschloo Sturm division is not exact",
            method="boschloo",
            side=work.direction,
            diagnostics={"kind": "invalid_certificate", "stage": work.stage},
        )
    return tuple(quotient)


def _signed_threshold(
    threshold: Polynomial, work: _Work
) -> tuple[bool, Literal["endpoint", "sturm"], tuple[int, int] | None]:
    original = work.primitive(threshold)
    if not original or original[0] >= 0 or _at_one(original, work) >= 0:
        return True, "endpoint", None
    if len(original) == 1:
        return False, "sturm", (0, 0)

    counts, last = _sturm_variations(original, work)
    if len(last) != 1:
        # The last primitive remainder divides both H and H'. Removing it
        # preserves every distinct root. Count roots with the resulting
        # square-free polynomial and its own derivative.
        square_free = _exact_quotient(original, last, work)
        counts, last = _sturm_variations(square_free, work)
        if len(last) != 1:
            raise NumericalError(
                "Boschloo Sturm chain did not terminate in a nonzero constant",
                method="boschloo",
                side=work.direction,
                diagnostics={"kind": "invalid_certificate", "stage": work.stage},
            )
    return counts[0] > counts[1], "sturm", counts


def decide(request: FixedNullRequest, *, limits: Limits = Limits()) -> Decision:
    """Compute one exact side decision or raise a structured resource refusal."""
    a, b, c, d = request.table
    effect = request.effect
    if isinstance(effect, Endpoint):
        supported = (
            (a == 0 or d == 0) if effect is Endpoint.ZERO else (c == 0 or b == 0)
        )
        other_side = "less" if effect is Endpoint.ZERO else "greater"
        accepted = supported or request.direction == other_side or request.alpha == 0
        return Decision(accepted, "structural", (), (), None, 0)

    work = _Work(limits, request.direction)
    n1, n0 = a + b, c + d
    states = (n1 + 1) * (n0 + 1)
    if states > limits.sample_states:
        work.refuse("sample_states", states)
    if n1 + n0 > limits.degree:
        work.refuse("degree", n1 + n0)
    for value in (effect, request.alpha):
        size = value.numerator.bit_length() + value.denominator.bit_length()
        if size > limits.input_bits:
            work.refuse("input_bits", size)

    mask, threshold = _ordered_objective(
        request.table, effect, request.alpha / 2, request.direction, work
    )
    accepted, basis, variations = _signed_threshold(threshold, work)
    return Decision(accepted, basis, mask, threshold, variations, work.used)


def replay(
    request: FixedNullRequest, claimed: Decision, *, limits: Limits = Limits()
) -> Decision:
    """Reconstruct the witness from its exact request and check every field."""
    decision = decide(request, limits=limits)
    if (
        type(claimed) is not Decision
        or decision != claimed
        or type(claimed.accepted) is not bool
        or type(claimed.basis) is not str
        or any(
            type(value) is not int
            for value in chain(
                (claimed.work,),
                chain.from_iterable(claimed.mask),
                claimed.threshold,
                claimed.variations or (),
            )
        )
    ):
        raise NumericalError(
            "Boschloo fixed-null replay disagreed with the witness",
            method="boschloo",
            side=request.direction,
            diagnostics={"kind": "invalid_certificate", "stage": "fixed_null"},
        )
    return decision
