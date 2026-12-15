"""Koopman-Nam score intervals for independent-binomial ratios."""

from __future__ import annotations

import math
from fractions import Fraction

from exactcis._numerics import _sample_ratio, normal_quantile
from exactcis._validation import validate_alpha, validate_independent_groups
from exactcis.estimands import Design, Estimand, get_method_spec
from exactcis.exceptions import NumericalError

_MAX_LOG_RATIO = 709.0


def _require_independent_ratio_design(design: Design, method: str) -> Design:
    if design not in {Design.COHORT_BINOMIAL, Design.CROSS_SECTIONAL}:
        from exactcis.exceptions import DesignError

        raise DesignError(
            "risk/prevalence-ratio inference requires Design.COHORT_BINOMIAL "
            "or Design.CROSS_SECTIONAL"
        )
    get_method_spec(design, Estimand.RR, method)
    return design


def _constrained_control_risk(
    a: int,
    b: int,
    c: int,
    d: int,
    ratio: float,
) -> float:
    """Return the restricted second-group risk under p1 = ratio * p0."""
    n1 = float(a + b)
    n0 = float(c + d)
    events = float(a + c)
    if events == 0.0:
        return 0.0
    # coef_a (= ratio * N or N) is no longer formed: the stable discriminant does
    # not reference it, and the smaller root is taken as 2*coef_c / (coef_b +
    # sqrt(D)), the rationalised form of (coef_b - sqrt(D)) / (2 * coef_a).
    #
    # The discriminant is formed as a sum of squares rather than as
    # coef_b**2 - 4*coef_a*coef_c. The two are algebraically identical, via
    #     (X + Y)**2 - (X - Y)**2 == 4*X*Y
    # together with (a + n0)*(n1 + c) - N*(a + c) == b*d, but the difference form
    # cancels catastrophically whenever b*d == 0: at (3, 0, 4, 0) with
    # ratio = 1 + 1e-9 its relative error reaches 1.0, which is the regime the
    # negative-result repair used to mask. The sum-of-squares form is exact there,
    # and is manifestly non-negative so no repair is required.
    if ratio >= 1.0:
        coef_b = n1 + c + (a + n0) / ratio
        coef_c = events / ratio
        discriminant = ((a + n0) / ratio - (n1 + c)) ** 2 + 4.0 * b * d / ratio
    else:
        coef_b = ratio * (n1 + c) + a + n0
        coef_c = events
        discriminant = ((a + n0) - ratio * (n1 + c)) ** 2 + 4.0 * ratio * b * d
    if not math.isfinite(discriminant):
        raise NumericalError(
            "constrained risk-ratio likelihood discriminant is not finite",
            method="score_rr",
        )
    if discriminant < 0.0:  # pragma: no cover - structurally unreachable
        raise NumericalError(
            "constrained risk-ratio likelihood has a negative discriminant",
            method="score_rr",
        )
    denominator = coef_b + math.sqrt(discriminant)
    if denominator <= 0.0 or not math.isfinite(denominator):
        raise NumericalError(
            "constrained risk-ratio MLE could not be evaluated", method="score_rr"
        )
    risk = 2.0 * coef_c / denominator
    return min(1.0, 1.0 / ratio, max(0.0, risk))


def _score_statistic(a: int, b: int, c: int, d: int, ratio: float) -> float:
    """Return the signed Koopman-Nam score statistic."""
    if not math.isfinite(ratio) or ratio <= 0.0:
        raise ValueError("the null ratio must be finite and positive")
    if ratio > 1.0:
        return -_score_statistic(c, d, a, b, 1.0 / ratio)

    n1, n0 = a + b, c + d
    p0 = _constrained_control_risk(a, b, c, d, ratio)
    p1 = ratio * p0
    delta = 1.0 - ratio
    num, den = ratio.as_integer_ratio()
    # Solve the same likelihood equation in q0 = 1 - p0. Near a
    # saturated fit, computing q0 by subtracting the rounded risk loses
    # the failures that determine the variance.
    # The linear coefficient is (n1 + n0 + d) * (1 - ratio) - (b + d).
    # Cancel the common integer part before rounding on unbalanced tables.
    linear = ((a + n0) * den - (n1 + n0 + d) * num) / den
    constant = d * delta
    quadratic = ratio * (n1 + n0)
    radical = math.sqrt(linear * linear + 4.0 * quadratic * constant)
    if linear < 0.0:
        q0 = (radical - linear) / (2.0 * quadratic)
    else:
        q0 = 2.0 * constant / (radical + linear) if constant else 0.0
    q1 = delta + ratio * q0

    # Form the observed contrast using exact counts and the exact value of
    # the binary64 trial ratio before rounding the small difference.
    contrast = (a * n0 * den - c * n1 * num) / (n1 * n0 * den)
    variance = p1 * q1 / n1 + ratio * p1 * q0 / n0
    if variance <= 0.0:
        if contrast == 0.0:
            return 0.0
        return math.copysign(math.inf, contrast)
    return contrast / math.sqrt(variance)


def _exact_score_comparison(
    a: int, b: int, c: int, d: int, ratio: float, target: float
) -> int:
    """Compare the score with its target at the original trial ratio.

    The caller uses this on nonsaturated tables with events in both groups,
    where the restricted variance is positive. Both floats are decoded
    exactly before any signs are tested.
    """
    r = Fraction.from_float(ratio)
    n1, n0 = a + b, c + d
    contrast = Fraction(a, n1) - r * Fraction(c, n0)
    level = Fraction.from_float(target)
    if contrast * level <= 0:
        return (contrast > level) - (contrast < level)

    quadratic = r * (n1 + n0)
    linear = a + n0 + r * (n1 + c)
    events = a + c
    discriminant = linear**2 - 4 * quadratic * events
    scaled = level**2 * r / (n1 * n0)
    radical_coefficient = scaled * (a + r * c)
    # Substituting the smaller likelihood root reduces the squared score
    # comparison to P - Q * sqrt(discriminant), with Q >= 0.
    rational_term = (
        2 * quadratic * (contrast**2 - scaled * events) + radical_coefficient * linear
    )
    if rational_term < 0:
        squared_sign = -1
    else:
        residual = rational_term**2 - radical_coefficient**2 * discriminant
        squared_sign = (residual > 0) - (residual < 0)
    return squared_sign if target > 0 else -squared_sign


def _invert_score(
    a: int,
    b: int,
    c: int,
    d: int,
    target_score: float,
    *,
    side: str,
) -> float:
    centre = (a * (c + d)) / (c * (a + b)) if a and c else 0.0
    center_log = math.log(centre) if centre else 0.0
    comparison_radius = 64 * math.ulp(centre)
    direction = 0.0 if side == "lower" else math.inf

    def target(ratio: float) -> float:
        if centre and abs(ratio - centre) <= comparison_radius:
            return _exact_score_comparison(a, b, c, d, ratio, target_score)
        value = _score_statistic(a, b, c, d, ratio) - target_score
        if math.isnan(value):
            raise NumericalError(
                "score inversion produced NaN", method="score_rr", side=side
            )
        return value

    span = 1.0
    while True:
        left_log = max(-_MAX_LOG_RATIO, center_log - span)
        right_log = min(_MAX_LOG_RATIO, center_log + span)
        left, right = math.exp(left_log), math.exp(right_log)
        f_left, f_right = target(left), target(right)
        if f_left == 0.0:
            return math.nextafter(left, direction)
        if f_right == 0.0:
            return math.nextafter(right, direction)
        if f_left > 0.0 > f_right:
            break
        if left_log == -_MAX_LOG_RATIO and right_log == _MAX_LOG_RATIO:
            raise NumericalError(
                "unable to bracket the requested score bound",
                method="score_rr",
                side=side,
            )
        span *= 2.0

    # Contract a sign-changing bracket on the ratio scale. A fixed tolerance
    # in log odds is too coarse for very narrow intervals. At adjacent
    # binary64 values, keep the outward side of the bracket.
    for _ in range(220):
        if math.nextafter(left, right) == right:
            return left if side == "lower" else right
        if left < right / 2.0:
            middle = math.sqrt(left) * math.sqrt(right)
        else:
            middle = left + (right - left) / 2.0
        value = target(middle)
        if value > 0.0:
            left = middle
        elif value < 0.0:
            right = middle
        else:
            return math.nextafter(middle, direction)
    raise NumericalError(
        "score inversion did not reach adjacent binary64 limits",
        method="score_rr",
        side=side,
    )


def ci_score_rr(
    a: int,
    b: int,
    c: int,
    d: int,
    alpha: float = 0.05,
    *,
    design: Design,
) -> tuple[float, float]:
    """Return a Koopman-Nam score interval for a risk/prevalence ratio.

    The rows are treated as two independent binomial groups. Under
    ``Design.CROSS_SECTIONAL`` the same row-proportion ratio is interpreted as
    a prevalence ratio. Empty groups are invalid. If both observed event
    counts are zero, the confidence set is ``(0, inf)``; otherwise structural
    zero and infinity endpoints are retained. Failed score inversion raises
    :class:`exactcis.NumericalError` and never falls back to Wald.
    """
    _require_independent_ratio_design(design, "score_rr")
    a, b, c, d = validate_independent_groups(a, b, c, d)
    alpha = validate_alpha(alpha)
    if a == 0 and c == 0:
        return 0.0, math.inf
    if b == 0 and d == 0:
        # With both rows all events, the constrained risks are (ratio, 1)
        # below one and (1, 1/ratio) above one. The squared score is
        # a * (1/ratio - 1) below one and c * (ratio - 1) above one.
        # Solve directly to resolve intervals narrower than the log-root
        # tolerance. Subtract the lower decrement after computing it.
        squared = normal_quantile(alpha / 2.0) ** 2
        lower = 1.0 - squared / (a + squared)
        upper = 1.0 + squared / c
        return min(lower, math.nextafter(1.0, 0.0)), max(
            upper, math.nextafter(1.0, math.inf)
        )
    critical = -normal_quantile(alpha / 2.0)
    lower = 0.0 if a == 0 else _invert_score(a, b, c, d, critical, side="lower")
    upper = math.inf if c == 0 else _invert_score(a, b, c, d, -critical, side="upper")
    if lower < 0.0 or lower >= upper:
        raise NumericalError(
            "score inversion returned invalid bounds", method="score_rr"
        )
    if a and c:
        exact = Fraction(a * (c + d), c * (a + b))
        if not lower <= exact <= upper:
            raise NumericalError(
                "score interval does not enclose the exact sample ratio",
                method="score_rr",
            )
        # The policy point is rounded at each division. Enclose it as well
        # as the exact centre so that its rounding cannot overturn a bracket.
        point = _sample_ratio(a, b, c, d)
        lower, upper = min(lower, point), max(upper, point)
    return lower, upper


__all__ = ["ci_score_rr"]
