"""Measure roundoff and sample the production ordered bound on fixed margins.

Use Python -I with an installed wheel and mpmath for retained cap-scale runs.
The bounded CI check runs the same calculations against the source package.
"""

import argparse
import hashlib
import json
import math
import os
import platform
import resource
import subprocess
import sys
import time
from pathlib import Path
from zipfile import ZipFile

import mpmath
from mpmath import mp

import exactcis
from exactcis import _numerics as num
from exactcis._capability import _BOUND_INFLATION

ROOT = Path(__file__).resolve().parents[1]


def tail_error(values) -> float:
    """Compare ordinary cumulative addition against compensated addition."""
    plain = compensated = carry = worst = 0.0
    for value in values:
        plain += value
        delta = value - carry
        updated = compensated + delta
        carry = (updated - compensated) - delta
        compensated = updated
        worst = max(worst, abs(plain - compensated))
    return worst


def measure(width: int) -> dict:
    start = time.perf_counter()
    n = width - 1
    margins = num.prepare_margins(n, n, n)
    centre = 0.0
    mode = margins.mode_index(centre)
    logs = margins._relative_log_masses(centre)
    low, high = margins._active_range(centre)
    _, probs = margins.probabilities(centre)
    maxima = dict(all_points=0.0, active=0.0, relevant=0.0)
    counts = dict(all_points=0, active=0, relevant=0)
    # Here mass is proportional to choose(n,k)^2. Evaluate each exact
    # rational adjacent ratio with one high-precision logarithm.
    for direction in (-1, 1):
        exact = mp.mpf(0)
        for k in range(mode, -1 if direction < 0 else width, direction):
            if k != mode:
                i = min(k, k - direction)
                exact += direction * 2 * mp.log(mp.mpf(n - i) / (i + 1))
            elif direction == 1:
                continue
            error = abs(float(logs[k] - exact))
            for key, use in (
                ("all_points", True),
                ("active", low <= k < high),
                ("relevant", probs[k] >= 1e-15),
            ):
                if use:
                    maxima[key] = max(maxima[key], error)
                    counts[key] += 1
    tail = max(tail_error(probs), tail_error(reversed(probs)))
    del logs, probs
    observed = mode + max(1, int(math.sqrt(n) * 0.65))
    probes = []
    for ordering in ("minlike", "blaker"):
        for offset in (0.0, 2 / math.sqrt(n)):
            left, right = offset - 1 / n, offset + 1 / n
            bound = num._ordered_p_upper_bound(
                margins, observed, left, right, ordering=ordering
            )
            values = [
                num.ordered_p_value(
                    n, n, n, observed, t, ordering=ordering, prepared=margins
                )
                for t in (left, offset, right)
            ]
            if not all(0 <= value <= bound <= 1 for value in values):
                raise ArithmeticError((width, ordering, values, bound))
            probes.append(
                dict(
                    ordering=ordering,
                    region=[left, right],
                    bound=bound,
                    p_left_mid_right=values,
                )
            )
    errors = {
        "active_relative_mass": math.expm1(maxima["active"]),
        "relevant_relative_mass": math.expm1(maxima["relevant"]),
        "tail_absolute": tail,
    }
    if counts["all_points"] != width or max(errors.values()) >= _BOUND_INFLATION:
        raise ArithmeticError((counts, errors))
    return dict(
        width=width,
        table=[observed, n - observed, n - observed, observed],
        counts=counts,
        max_abs_log_error=maxima,
        errors=errors,
        inflation_over_error={
            k: _BOUND_INFLATION / v if v else None for k, v in errors.items()
        },
        probes=probes,
        violations=0,
        seconds=time.perf_counter() - start,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wheel", type=Path)
    args = parser.parse_args()
    mp.dps = 60
    digest = None
    if args.wheel:
        base = Path(exactcis.__file__).resolve().parent
        if "site-packages" not in base.parts:
            raise SystemExit("expected an installed wheel")
        with ZipFile(args.wheel) as archive:
            for name in archive.namelist():
                if name.startswith("exactcis/"):
                    data = archive.read(name)
                    if (base.parent / name).read_bytes() != data or (
                        ROOT / "src" / name
                    ).read_bytes() != data:
                        raise SystemExit("source, wheel or import differs")
        digest = hashlib.sha256(args.wheel.read_bytes()).hexdigest()
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    rows = [measure(w) for w in ((100000, 1000000) if digest else (101, 10001))]
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(
        json.dumps(
            dict(
                source_commit_sha=commit,
                package_version=exactcis.__version__,
                wheel_sha256=digest,
                python=platform.python_version(),
                platform=platform.platform(),
                workflow_run_id=os.getenv("GITHUB_RUN_ID", "local"),
                mpmath=mpmath.__version__,
                digits=mp.dps,
                inflation=_BOUND_INFLATION,
                rows=rows,
                peak_rss_bytes=peak if sys.platform == "darwin" else peak * 1024,
            ),
            indent=2,
            allow_nan=False,
        )
    )


if __name__ == "__main__":
    main()
