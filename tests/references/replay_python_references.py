"""Regenerate the retained mpmath and statsmodels reference cases."""

from __future__ import annotations

import argparse
import json
import math
import platform
from importlib.metadata import version
from pathlib import Path

import generate_conditional_mpmath as fnch
import numpy as np
from statsmodels.stats.contingency_tables import StratifiedTable


def conditional(case: dict) -> dict:
    table = tuple(case["table"])
    a, b, c, d = table
    lower = max(0, a + c - (c + d))
    upper = min(a + c, a + b)
    results = {}
    for name, midp in (("conditional", False), ("midp", True)):
        lo = (
            0.0
            if a == lower
            else float(fnch.endpoint(table, midp=midp, upper_tail=True))
        )
        hi = (
            "Infinity"
            if a == upper
            else float(fnch.endpoint(table, midp=midp, upper_tail=False))
        )
        values = [lo, hi]
        results[name] = {
            "interval": values,
            "matches": all(
                math.isclose(float(actual), float(expected), rel_tol=2e-9, abs_tol=2e-9)
                for actual, expected in zip(values, case[name], strict=True)
            ),
        }
    return {"table": case["table"], "methods": results}


def pooled(case: dict) -> dict:
    matrices = [np.array(table, dtype=float).reshape(2, 2) for table in case["strata"]]
    fit = StratifiedTable(np.stack(matrices, axis=2), shift_zeros=False)
    point = float(fit.oddsratio_pooled)
    interval = list(
        map(float, fit.oddsratio_pooled_confint(alpha=0.05, method="normal"))
    )
    actual = [point, *interval]
    expected = [case["point"], *case["interval"]]
    return {
        "strata": case["strata"],
        "point": point,
        "interval": interval,
        "matches": all(
            math.isclose(left, right, rel_tol=2e-12)
            for left, right in zip(actual, expected, strict=True)
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Frozen reference JSON directory")
    args = parser.parse_args()
    installed = {
        name: version(name)
        for name in ("mpmath", "statsmodels", "numpy", "scipy", "pandas")
    }
    if installed["mpmath"] != "1.3.0" or installed["statsmodels"] != "0.14.5":
        parser.error("This replay requires mpmath 1.3.0 and statsmodels 0.14.5")
    fnch_fixture = json.loads((args.directory / "conditional_mpmath.json").read_bytes())
    pooled_fixture = json.loads(
        (args.directory / "statsmodels_pooled.json").read_bytes()
    )
    fnch_options = fnch_fixture["metadata"]["exact_options"]
    pooled_options = pooled_fixture["metadata"]["exact_options"]
    if fnch_options["alpha"] != 0.05 or fnch_options["decimal_precision"] != 80:
        parser.error("FNCH options changed")
    if pooled_options["alpha"] != 0.05 or pooled_options["shift_zeros"] is not False:
        parser.error("Pooled options changed")
    if len(fnch_fixture["cases"]) != len(fnch.TABLES) or {
        tuple(case["table"]) for case in fnch_fixture["cases"]
    } != set(fnch.TABLES):
        parser.error("FNCH case selection changed")
    if (
        len(pooled_fixture["cases"]) != 2
        or len({tuple(map(tuple, case["strata"])) for case in pooled_fixture["cases"]})
        != 2
    ):
        parser.error("Pooled case selection changed")
    fnch.mp.mp.dps = 80
    fnch_results = [conditional(case) for case in fnch_fixture["cases"]]
    pooled_results = [pooled(case) for case in pooled_fixture["cases"]]
    passed = all(
        result["matches"] for row in fnch_results for result in row["methods"].values()
    ) and all(row["matches"] for row in pooled_results)
    print(
        json.dumps(
            {
                "passed": passed,
                "python": platform.python_version(),
                "platform": platform.platform(),
                "packages": installed,
                "fnch_options": fnch_options,
                "pooled_options": {**pooled_options, "method": "normal"},
                "mpmath": fnch_results,
                "statsmodels": pooled_results,
            },
            indent=2,
            allow_nan=False,
        )
    )
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
