"""Exact rational-cell certificates for Boschloo outward hulls.

Unclassified cells remain in the outer set. Only certified rejection can remove
a cell. A successful finite endpoint additionally needs a checked accepted
anchor and the requested excess bound in odds-ratio coordinates.
"""

from __future__ import annotations

import math
from dataclasses import asdict, dataclass, replace
from fractions import Fraction
from itertools import product
from math import comb
from typing import Literal, TypeAlias

from exactcis._capability import (
    _BOSCHLOO_COEFFICIENT_BITS,
    _BOSCHLOO_DEGREE,
    _BOSCHLOO_EFFECT_CELLS,
    _BOSCHLOO_EFFECT_DEPTH,
    _BOSCHLOO_INPUT_BITS,
    _BOSCHLOO_NUISANCE_DEPTH,
    _BOSCHLOO_SAMPLE_STATES,
    _BOSCHLOO_WORK,
)
from exactcis._unconditional import fixed_null as fixed
from exactcis._validation import Table
from exactcis.estimands import Design
from exactcis.exceptions import NumericalError, ValidationError

Polynomial = fixed.Polynomial
Matrix: TypeAlias = tuple[Polynomial, ...]
_DIRECTIONS: tuple[fixed.Direction, ...] = ("greater", "less")


@dataclass(frozen=True, slots=True)
class Limits:
    arithmetic: fixed.Limits = fixed.Limits(
        sample_states=_BOSCHLOO_SAMPLE_STATES,
        degree=_BOSCHLOO_DEGREE,
        input_bits=_BOSCHLOO_INPUT_BITS,
        coefficient_bits=_BOSCHLOO_COEFFICIENT_BITS,
        work=_BOSCHLOO_WORK,
    )
    effect_depth: int = _BOSCHLOO_EFFECT_DEPTH
    cells: int = _BOSCHLOO_EFFECT_CELLS
    nuisance_depth: int = _BOSCHLOO_NUISANCE_DEPTH

    def __post_init__(self) -> None:
        if any(
            type(value) is not int
            for value in (self.effect_depth, self.cells, self.nuisance_depth)
        ):
            raise ValueError("global partition limits must be exact integers")
        if not 0 <= self.effect_depth <= 60 or not 1 <= self.cells <= 2048:
            raise ValueError("unsupported global effect budget")
        if not 0 <= self.nuisance_depth <= _BOSCHLOO_NUISANCE_DEPTH:
            raise ValueError("unsupported nuisance subdivision budget")


@dataclass(frozen=True, slots=True)
class Rejection:
    direction: fixed.Direction
    cover: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Cell:
    path: str
    rejection: Rejection | None = None


@dataclass(frozen=True, slots=True)
class Certificate:
    cells: tuple[Cell, ...]
    anchors: tuple[Fraction, ...]  # finite effects, in compact coordinates
    full: bool = False


@dataclass(frozen=True, slots=True)
class Hull:
    kind: Literal["empty", "full", "hull"]
    inner: tuple[Fraction, Fraction] | None
    outer: tuple[Fraction, Fraction] | None


def _invalid(message: str) -> NumericalError:
    return NumericalError(
        message,
        method="boschloo",
        diagnostics={"kind": "invalid_certificate", "stage": "global_hull"},
    )


def _interval(path: str, depth: int) -> tuple[Fraction, Fraction]:
    if type(path) is not str or len(path) > depth or set(path) - {"0", "1"}:
        raise _invalid("invalid dyadic cell")
    index = int(path, 2) if path else 0
    divisor = 1 << len(path)
    return Fraction(index, divisor), Fraction(index + 1, divisor)


def _partition(paths: tuple[str, ...], depth: int) -> None:
    cursor = Fraction(0)
    for path in paths:
        lo, hi = _interval(path, depth)
        if lo != cursor:
            raise _invalid("dyadic cells overlap or leave a gap")
        cursor = hi
    if cursor != 1:
        raise _invalid("dyadic cells do not cover the complete domain")


def _split(row: Polynomial, work: fixed._Work) -> tuple[Polynomial, Polynomial]:
    """Midpoint de Casteljau subdivision with one common positive scale."""
    degree = len(row) - 1
    left = [work.times(row[0], 1 << degree)]
    right = [work.times(row[-1], 1 << degree)]
    for remaining in range(degree - 1, -1, -1):
        row = tuple(work.plus(a, b) for a, b in zip(row, row[1:]))
        left.append(work.times(row[0], 1 << remaining))
        right.append(work.times(row[-1], 1 << remaining))
    return tuple(left), tuple(reversed(right))


def _restrict(row: Polynomial, path: str, work: fixed._Work) -> Polynomial:
    for side in path:
        left, right = _split(row, work)
        row = right if side == "1" else left
    return row


def _positive_scales(degree: int, work: fixed._Work) -> Polynomial:
    """Integer controls proportional to raw coefficients divided by binomials."""
    divisors = tuple(comb(degree, i) for i in range(degree + 1))
    common = 1
    for divisor in divisors:
        common = work.times(common, divisor)
    return tuple(common // divisor for divisor in divisors)


def _strict_negative(row: Polynomial, path: str) -> bool:
    # All Bernstein basis entries are positive inside the cell. Its two
    # endpoints are also covered unless they are the separate structural nulls.
    return (
        max(row) <= 0
        and min(row) < 0
        and ("1" not in path or row[0] < 0)
        and ("0" not in path or row[-1] < 0)
    )


def _convolve(left: Polynomial, right: Polynomial, work: fixed._Work) -> Polynomial:
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            if a and b:
                result[i + j] = work.plus(result[i + j], work.times(a, b))
    return tuple(result)


class _Model:
    def __init__(
        self,
        table: Table,
        design: Design,
        alpha: Fraction,
        limits: Limits,
        *,
        work: fixed._Work | None = None,
    ) -> None:
        req = fixed.FixedNullRequest(
            table, design, fixed.Endpoint.ZERO, alpha, "greater"
        )
        self.table, self.design, self.alpha = req.table, design, alpha
        self.limits = limits
        self.work = (
            fixed._Work(limits.arithmetic, None, stage="global_hull")
            if work is None
            else work
        )
        a, b, c, d = self.table
        self.n1, self.n0 = a + b, c + d
        self.size = self.n1 + self.n0
        self.structural = tuple(
            all(
                fixed.decide(
                    fixed.FixedNullRequest(table, design, endpoint, alpha, side)
                ).accepted
                for side in _DIRECTIONS
            )
            for endpoint in fixed.Endpoint
        )
        self.full = alpha == 0 or a == c == 0 or b == d == 0
        self.outcomes: tuple[tuple[int, int], ...] = ()
        self.weights: tuple[int, ...] = ()
        self.comparisons: dict[fixed.Direction, tuple[Polynomial, ...]] = {}
        self.effect_scale: Polynomial = ()
        self.nuisance_scale: Polynomial = ()
        if self.full:
            return
        states = (self.n1 + 1) * (self.n0 + 1)
        if states > limits.arithmetic.sample_states:
            raise self.refuse(
                "sample_states", "Boschloo effect model exceeds the sample cap", states
            )
        degree = max(2 * self.n1, self.size)
        if degree > limits.arithmetic.degree:
            raise self.refuse(
                "degree", "Boschloo effect model exceeds the degree cap", degree
            )
        alpha_bits = alpha.numerator.bit_length() + alpha.denominator.bit_length()
        if alpha_bits > limits.arithmetic.input_bits:
            raise self.refuse(
                "input_bits",
                "Boschloo effect model exceeds the alpha bit cap",
                alpha_bits,
            )
        self.outcomes = tuple(product(range(self.n1 + 1), range(self.n0 + 1)))
        self.weights = tuple(
            self.work.times(comb(self.n1, x), comb(self.n0, y))
            for x, y in self.outcomes
        )
        self.effect_scale = _positive_scales(self.n1, self.work)
        self.nuisance_scale = _positive_scales(self.size, self.work)
        self.comparisons = {
            "greater": self._comparisons("greater"),
            "less": self._comparisons("less"),
        }

    def _comparisons(self, direction: fixed.Direction) -> tuple[Polynomial, ...]:
        scales = _positive_scales(2 * self.n1, self.work)
        denominator = [[0] * (self.n1 + 1) for _ in range(self.size + 1)]
        for (x, y), weight in zip(self.outcomes, self.weights):
            denominator[x + y][x] = weight

        def tail(total: int, x: int) -> Polynomial:
            row = denominator[total]
            if direction == "greater":
                return (0,) * x + tuple(row[x:])
            return tuple(row[: x + 1]) + (0,) * (self.n1 - x)

        a, _, c, _ = self.table
        observed_tail = tail(a + c, a)
        observed_total = tuple(denominator[a + c])
        comparisons = []
        for x, y in self.outcomes:
            left = _convolve(tail(x + y, x), observed_total, self.work)
            right = _convolve(observed_tail, tuple(denominator[x + y]), self.work)
            comparisons.append(
                tuple(
                    self.work.times(self.work.plus(first, -second), scale)
                    for first, second, scale in zip(left, right, scales)
                )
            )
        return tuple(comparisons)

    def refuse(
        self, limit: str, message: str, actual: int, *, cell: str | None = None
    ) -> NumericalError:
        return NumericalError(
            message,
            method="boschloo",
            diagnostics={
                "kind": "resource_exhausted",
                "stage": "global_hull",
                "limit": limit,
                "actual": actual,
                "capability": asdict(self.limits),
                "work_used": self.work.used,
                "cell": cell,
            },
        )

    def accepted(self, compact: Fraction) -> bool:
        if type(compact) is not Fraction or not 0 < compact < 1:
            raise _invalid("a finite hull anchor must be a rational point in (0,1)")
        bits = compact.numerator.bit_length() + compact.denominator.bit_length()
        if bits > self.limits.arithmetic.input_bits:
            raise self.refuse("input_bits", "Boschloo anchor exceeds the bit cap", bits)
        odds = compact / (1 - compact)
        for direction in _DIRECTIONS:
            remaining = self.limits.arithmetic.work - self.work.used
            decision = fixed.decide(
                fixed.FixedNullRequest(
                    self.table, self.design, odds, self.alpha, direction
                ),
                limits=replace(self.limits.arithmetic, work=remaining),
            )
            self.work.spend(decision.work)
            if not decision.accepted:
                return False
        return True

    def upper_objective(self, path: str, direction: fixed.Direction) -> Matrix:
        level = self.alpha / 2
        rows = [[0] * (self.size + 1) for _ in range(self.n1 + 1)]
        for (x, y), weight, compare in zip(
            self.outcomes, self.weights, self.comparisons[direction]
        ):
            controls = _restrict(compare, path, self.work)
            excluded = _strict_negative(tuple(-v for v in controls), path)
            raw = -level.numerator if excluded else level.denominator - level.numerator
            value = self.work.times(raw, weight)
            value = self.work.times(
                self.work.times(value, self.effect_scale[x]), self.nuisance_scale[x + y]
            )
            rows[x][x + y] = value
        return tuple(
            zip(*(_restrict(tuple(column), path, self.work) for column in zip(*rows)))
        )

    @staticmethod
    def negative(rows: Matrix, effect_path: str) -> bool:
        # Nonpositive controls bound the interior in q. Strict bounds at the
        # two q endpoints ensure there is no zero witness anywhere in the cell.
        return (
            all(max(row) <= 0 for row in rows)
            and _strict_negative(tuple(row[0] for row in rows), effect_path)
            and _strict_negative(tuple(row[-1] for row in rows), effect_path)
        )

    def reject(self, effect_path: str) -> Rejection | None:
        for direction in _DIRECTIONS:
            pending = [("", self.upper_objective(effect_path, direction))]
            leaves = []
            while pending:
                path, rows = pending.pop()
                if self.negative(rows, effect_path):
                    leaves.append(path)
                elif len(path) == self.limits.nuisance_depth:
                    break
                else:
                    pairs = tuple(_split(row, self.work) for row in rows)
                    left, right = tuple(zip(*pairs))
                    pending.extend(((path + "1", right), (path + "0", left)))
            else:
                return Rejection(direction, tuple(leaves))
        return None

    def verify_rejection(self, cell: Cell, rejection: Rejection) -> None:
        if rejection.direction not in ("greater", "less"):
            raise _invalid("unknown rejection direction")
        if type(rejection.cover) is not tuple:
            raise _invalid("invalid nuisance cover structure")
        if len(rejection.cover) > 1 << self.limits.nuisance_depth:
            raise _invalid("nuisance certificate exceeds its leaf cap")
        _partition(rejection.cover, self.limits.nuisance_depth)
        rows = self.upper_objective(cell.path, rejection.direction)
        for path in rejection.cover:
            restricted = tuple(_restrict(row, path, self.work) for row in rows)
            if not self.negative(restricted, cell.path):
                raise _invalid("a nuisance leaf lacks a strict rejection certificate")


def _odds(compact: Fraction) -> Fraction:
    return compact / (1 - compact)


def _within(
    outer: Fraction, inner: Fraction, endpoint: Fraction, tolerance: Fraction
) -> bool:
    if outer == endpoint:
        return inner == endpoint
    if inner == endpoint:
        return False
    if outer == inner:
        return True
    if outer == 1 or inner == 1:
        return False
    return abs(_odds(outer) - _odds(inner)) <= tolerance


def _extents(
    cells: list[Cell], anchors: set[Fraction], limits: Limits
) -> tuple[Fraction, Fraction] | None:
    remaining = [cell.path for cell in cells if cell.rejection is None]
    extremes = set(anchors)
    if remaining:
        extremes.add(_interval(remaining[0], limits.effect_depth)[0])
        extremes.add(_interval(remaining[-1], limits.effect_depth)[1])
    return (min(extremes), max(extremes)) if extremes else None


def _tolerance(value: Fraction) -> None:
    if type(value) is not Fraction or value < 0:
        raise ValidationError(
            "hull endpoint excess tolerance must be an exact rational"
        )


def _anchors(model: _Model) -> set[Fraction]:
    return {Fraction(i) for i, accepted in enumerate(model.structural) if accepted}


def construct(
    table: Table,
    design: Design,
    alpha: Fraction,
    tolerance: Fraction,
    *,
    limits: Limits = Limits(),
) -> Certificate:
    """Build a bounded complete partition, with outer enclosures for mixed cells."""
    _tolerance(tolerance)
    return _construct(_Model(table, design, alpha, limits), tolerance)


def _construct(model: _Model, tolerance: Fraction) -> Certificate:
    limits = model.limits
    if model.full:
        return Certificate((), (), True)
    cells = [Cell("")]
    anchors = _anchors(model)
    while True:
        outer = _extents(cells, anchors, limits)
        finite_anchors = tuple(sorted(anchors - {Fraction(0), Fraction(1)}))
        if outer is None:
            return Certificate(tuple(cells), finite_anchors)
        if anchors:
            left_done = _within(outer[0], min(anchors), Fraction(0), tolerance)
            right_done = _within(outer[1], max(anchors), Fraction(1), tolerance)
            if left_done and right_done:
                return Certificate(tuple(cells), finite_anchors)
        pending = [i for i, cell in enumerate(cells) if cell.rejection is None]
        if not anchors:
            index = min(pending, key=lambda i: len(cells[i].path))
        else:
            index = pending[-1] if left_done else pending[0]
        path = cells[index].path
        rejection = model.reject(path)
        if rejection is not None:
            cells[index] = Cell(path, rejection)
            continue
        lo, hi = _interval(path, limits.effect_depth)
        middle = (lo + hi) / 2
        if model.accepted(middle):
            anchors.add(middle)
            updated = _extents(cells, anchors, limits)
            if (
                updated
                and _within(updated[0], min(anchors), Fraction(0), tolerance)
                and _within(updated[1], max(anchors), Fraction(1), tolerance)
            ):
                return Certificate(
                    tuple(cells), tuple(sorted(anchors - {Fraction(0), Fraction(1)}))
                )
        if len(cells) >= limits.cells or len(path) >= limits.effect_depth:
            raise model.refuse(
                "effect_partition",
                "Boschloo hull exceeds its effect refinement budget",
                len(cells) + 1,
                cell=path,
            )
        cells[index : index + 1] = [Cell(path + "0"), Cell(path + "1")]


def replay(
    table: Table,
    design: Design,
    alpha: Fraction,
    tolerance: Fraction,
    certificate: Certificate,
    *,
    limits: Limits = Limits(),
) -> Hull:
    """Verify the complete partition, exact acceptance anchors and T1-min extents."""
    _tolerance(tolerance)
    return _replay(_Model(table, design, alpha, limits), tolerance, certificate)


def _replay(model: _Model, tolerance: Fraction, certificate: Certificate) -> Hull:
    limits = model.limits
    if (
        type(certificate) is not Certificate
        or type(certificate.full) is not bool
        or type(certificate.cells) is not tuple
        or type(certificate.anchors) is not tuple
    ):
        raise _invalid("invalid global certificate structure")
    if certificate.full or model.full:
        if (
            certificate.full is not True
            or not model.full
            or certificate.cells
            or certificate.anchors
        ):
            raise _invalid("the exact full-domain certificate did not replay")
        whole = Fraction(0), Fraction(1)
        return Hull("full", whole, whole)
    if not certificate.cells or len(certificate.cells) > limits.cells:
        raise _invalid("invalid effect partition length")
    if len(certificate.anchors) > 2 * limits.cells:
        raise _invalid("too many hull anchors")
    if any(
        type(cell) is not Cell
        or (cell.rejection is not None and type(cell.rejection) is not Rejection)
        for cell in certificate.cells
    ):
        raise _invalid("invalid effect cell structure")
    _partition(tuple(cell.path for cell in certificate.cells), limits.effect_depth)
    for cell in certificate.cells:
        if cell.rejection is not None:
            model.verify_rejection(cell, cell.rejection)
    anchors = _anchors(model)
    for point in certificate.anchors:
        if type(point) is not Fraction or point in anchors or not model.accepted(point):
            raise _invalid("a hull anchor is duplicated or lacks exact acceptance")
        anchors.add(point)
    outer = _extents(list(certificate.cells), anchors, limits)
    if outer is None:
        return Hull("empty", None, None)
    if not anchors:
        raise _invalid("an outer hull lacks exact inner acceptance")
    inner = min(anchors), max(anchors)
    if not _within(outer[0], inner[0], Fraction(0), tolerance) or not _within(
        outer[1], inner[1], Fraction(1), tolerance
    ):
        raise _invalid("the exact hull exceeds its endpoint tolerance")
    return Hull("hull", inner, outer)


def certified_hull(
    table: Table,
    design: Design,
    alpha: Fraction,
    tolerance: Fraction,
    *,
    limits: Limits = Limits(),
) -> Hull:
    """Construct and replay with a single cumulative arithmetic allowance."""
    _tolerance(tolerance)
    producer = _Model(table, design, alpha, limits)
    candidate = _construct(producer, tolerance)
    checker = _Model(table, design, alpha, limits, work=producer.work)
    return _replay(checker, tolerance, candidate)


def outward_binary64(hull: Hull, tolerance: Fraction) -> tuple[float, float]:
    """Convert checked exact endpoints outward, including the final float excess."""
    _tolerance(tolerance)
    if hull.outer is None or hull.inner is None:
        raise _invalid("an empty hull has no interval endpoints")
    result = []
    for i, (outer, inner) in enumerate(zip(hull.outer, hull.inner)):
        if outer == inner and outer in (0, 1):
            result.append(0.0 if outer == 0 else math.inf)
            continue
        if not 0 < outer < 1 or not 0 < inner < 1:
            raise _invalid("a finite bound has a structural endpoint")
        bound = _odds(outer)
        try:
            value = float(bound)
        except OverflowError as error:
            raise _invalid("a finite hull endpoint overflowed binary64") from error
        if not math.isfinite(value) or value <= 0:
            raise _invalid("a finite hull endpoint is outside binary64 range")
        rounded = Fraction.from_float(value)
        if (i == 0 and rounded > bound) or (i == 1 and rounded < bound):
            value = math.nextafter(value, -math.inf if i == 0 else math.inf)
        if not math.isfinite(value) or value <= 0:
            raise _invalid("outward rounding produced a structural endpoint")
        rounded = Fraction.from_float(value)
        if (i == 0 and rounded > bound) or (i == 1 and rounded < bound):
            raise _invalid("a rounded endpoint is inside its exact bound")
        if abs(rounded - _odds(inner)) > tolerance:
            raise _invalid("outward binary64 excess exceeds the endpoint tolerance")
        result.append(value)
    return result[0], result[1]
