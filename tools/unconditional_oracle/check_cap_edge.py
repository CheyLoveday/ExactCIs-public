"""Measure installed Boschloo hulls at the degree cap against exact probes."""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from itertools import product
from pathlib import Path

from exactcis import Design, NumericalError, exact_ci_boschloo
from tests.unconditional import _oracle


def _outside_probes(
    n1: int, n0: int, a: int, c: int, alpha: float, lower: float, upper: float
) -> int:
    if not 0 <= lower <= upper:
        raise AssertionError("invalid hull endpoints")
    odds_probes = []
    if lower > 0:
        odds_probes.append(Fraction(math.nextafter(lower, 0.0)))
    if math.isfinite(upper):
        odds_probes.append(Fraction(math.nextafter(upper, math.inf)))
    level = Fraction(alpha) / 2
    nuisance_grid = [Fraction(i, 16) for i in range(17)]
    for odds in odds_probes:
        has_witness = []
        for side in ("less", "greater"):
            mask = _oracle.rejection_mask(n1, n0, (a, c), odds, side)
            has_witness.append(
                any(
                    _oracle.mask_probability(n1, n0, mask, odds, q) >= level
                    for q in nuisance_grid
                )
            )
        if all(has_witness):
            raise AssertionError(f"accepted probe {odds} outside the returned hull")
    return len(odds_probes)


def measure() -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    for n1 in range(1, 7):
        n0 = 12 - n1
        observed1 = sorted({0, n1 // 2, n1})
        observed0 = sorted({0, n0 // 2, n0})
        for a, c, alpha in product(observed1, observed0, (0.01, 0.05, 0.2)):
            table = a, n1 - a, c, n0 - c
            row: dict[str, object] = {"table": table, "alpha_hex": alpha.hex()}
            try:
                lower, upper = exact_ci_boschloo(
                    *table, alpha, design=Design.COHORT_BINOMIAL
                )
            except NumericalError as exc:
                if exc.diagnostics.get("kind") != "resource_exhausted":
                    raise
                row.update(outcome="refused", diagnostic=exc.diagnostics)
            else:
                probes = _outside_probes(n1, n0, a, c, alpha, lower, upper)
                row.update(
                    outcome="returned",
                    endpoints_hex=[lower.hex(), upper.hex()],
                    outside_probe_count=probes,
                )
            rows.append(row)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    payload = json.dumps(measure(), indent=2) + "\n"
    arguments.output.write_text(payload, encoding="utf-8")
