"""Measure installed wheel calls with python -I, outside the checkout."""

import argparse
import datetime as dt
import hashlib
import json
import platform
import subprocess
import time
from pathlib import Path
from zipfile import ZipFile

import exactcis as x

ROOT = Path(__file__).resolve().parents[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path)
    args = parser.parse_args()
    installed = Path(x.__file__).resolve().parent
    if "site-packages" not in installed.parts:
        raise SystemExit("an installed package is required")
    with ZipFile(args.wheel) as archive:
        members = {n for n in archive.namelist() if n.startswith("exactcis/")}
        package = {
            p.relative_to(installed.parent).as_posix(): p.read_bytes()
            for p in installed.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts
        }
        if members != package.keys() or any(
            archive.read(n) != package[n]
            or (ROOT / "src" / n).read_bytes() != package[n]
            for n in members
        ):
            raise SystemExit("wheel, installed package and source must match")
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
    ).strip()
    subprocess.run(
        ["git", "diff", "--exit-code", "HEAD", "--", "src"], cwd=ROOT, check=True
    )
    stamp = {
        "package_version": x.__version__,
        "git_commit": commit,
        "python_version": platform.python_version(),
        "platform": platform.platform(),
        "date": dt.date.today().isoformat(),
        "measurement_kind": "clean wheel public API timing",
    }
    rows = []
    for table, method in [
        ((20, 10, 15, 25), "conditional"),
        ((100, 50, 80, 120), "conditional"),
        ((500, 250, 250, 1000), "conditional"),
        ((1500, 1500, 1500, 1500), "conditional"),
        ((50000,) * 4, "minlike"),
        ((500000,) * 4, "minlike"),
    ]:
        a, b, c, d = table
        width = min(a + c, a + b) - max(0, a - d) + 1
        fn = getattr(x, "exact_ci_" + method)
        start = time.perf_counter()
        try:
            fn(*table, 0.05, design=x.Design.CASE_CONTROL_FIXED_MARGIN)
        except x.NumericalError as exc:
            elapsed = time.perf_counter() - start
            if width != 1_000_001 or "above support width" not in str(exc):
                raise
            outcome = "raises NumericalError at preflight"
        else:
            elapsed = time.perf_counter() - start
            if width == 1_000_001:
                raise RuntimeError("expected ordered preflight refusal")
            outcome = "returns"
        rows.append(
            dict(
                table=f"{table}; W={width:,}",
                method=method,
                seconds=elapsed,
                outcome=outcome,
                **stamp,
            )
        )
    print(
        json.dumps(
            {
                "schema_version": 1,
                "wheel_sha256": hashlib.sha256(args.wheel.read_bytes()).hexdigest(),
                "measurement_method": "One direct call per row at alpha 0.05 in a "
                "clean wheel installation. Wall time starts after imports "
                "with no profiler. "
                "These observations are illustrative and machine specific.",
                "rows": rows,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
