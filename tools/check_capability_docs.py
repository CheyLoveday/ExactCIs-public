#!/usr/bin/env python3
"""Generate and verify capability and timing blocks in the methods document."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import runpy
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DOC = Path("docs_md/methods.md")
EVIDENCE = Path("tools/timing_evidence.json")
GUIDANCE = (Path("README.md"), Path("AGENTS.md"), Path("docs_md/api.md"))
GUIDANCE_START = "<!-- exactcis-fixed-margin:start -->"
GUIDANCE_END = "<!-- exactcis-fixed-margin:end -->"
LIMITS_START = "<!-- exactcis-capability-table:start -->"
LIMITS_END = "<!-- exactcis-capability-table:end -->"
TIMINGS_START = "<!-- exactcis-timing-table:start -->"
TIMINGS_END = "<!-- exactcis-timing-table:end -->"
RUNTIME_START = "<!-- exactcis-conditional-runtime:start -->"
RUNTIME_END = "<!-- exactcis-conditional-runtime:end -->"
CONDITIONAL_RUNTIME = (
    "Conditional and Mid-P point evaluations walk outward from the conditional\n"
    "mode. After a binary64 underflow probe succeeds, they skip each remaining\n"
    "tail once its relative mass rounds to zero. When the probe fails, they\n"
    "use the full recurrence. Ordered-hull cell bounds use the full support\n"
    "to enclose masses and ranks across each parameter cell."
)


def _capability(root: Path) -> dict[str, Any]:
    """Load the dependency-free canonical capability module from ``root``."""
    return runpy.run_path(root / "src/exactcis/_capability.py")


def _value(capability: dict[str, Any], name: str, expected: type[Any]) -> Any:
    """Return one typed capability value or report a malformed canonical source."""
    value = capability.get(name)
    if isinstance(value, bool) or not isinstance(value, expected):
        raise ValueError(f"capability value {name} is missing or has the wrong type")
    return value


def render_limits(root: Path) -> str:
    """Render documented operational limits from ``exactcis._capability``."""
    capability = _capability(root)
    count = _value(capability, "_MAXIMUM_CELL_COUNT", int)
    alpha_margin = _value(capability, "_ALPHA_STABILITY_MARGIN", float)
    prepare_width = _value(capability, "_PREPARE_MAX_WIDTH", int)
    hull_width = _value(capability, "_HULL_MAX_WIDTH", int)
    budget = _value(capability, "_HULL_BOUND_BUDGET", int)
    depth = _value(capability, "_HULL_CERTIFY_DEPTH", int)
    log_tolerance = _value(capability, "_ROOT_TOL", float)
    alpha = f"{alpha_margin:.0e}"
    lines = [
        "| documented capability | value | applicability / failure contract |",
        "|---|---:|---|",
        (
            f"| Cell-count bound | `{count:,}` per cell | `ValidationError` before "
            "numerical work |"
        ),
        (
            f"| Certified alpha domain | `{alpha} < alpha < 1 - {alpha}` | "
            "`ValidationError` outside the open domain |"
        ),
        (
            f"| Preparation support-width cap | `{prepare_width:,}` | `conditional`, "
            "`midp`; `NumericalError` before support preparation |"
        ),
        (
            f"| Ordered-hull support-width cap | `{hull_width:,}` | `minlike`, "
            "`blaker`; `NumericalError` before ordered-hull preparation |"
        ),
        (
            f"| Ordered-hull evaluation budget | `{budget:,}` | certification can "
            "refuse below the width cap |"
        ),
        (
            f"| Ordered-hull recursion-depth cap | `{depth:,}` | one rejection "
            "certificate |"
        ),
        (
            f"| Ordered-hull log-scale refinement target | `{log_tolerance:g}` "
            "| scaled by `max(1, abs(log(OR)))`; rank ambiguity can stall refinement |"
        ),
    ]
    boschloo = (
        ("Sample states", "SAMPLE_STATES", "size of the Cartesian outcome space"),
        ("Degree", "DEGREE", "maximum of twice the first group total and both totals"),
        (
            "Input bits",
            "INPUT_BITS",
            "reduced rational numerator plus denominator bits",
        ),
        (
            "Coefficient bits",
            "COEFFICIENT_BITS",
            "precharged integer coefficient growth",
        ),
        ("Arithmetic work", "WORK", "shared by construction and replay"),
        (
            "Effect leaves",
            "EFFECT_CELLS",
            "simultaneous leaves in the complete partition",
        ),
        ("Effect depth", "EFFECT_DEPTH", "dyadic subdivisions in effect space"),
        ("Nuisance depth", "NUISANCE_DEPTH", "dyadic subdivisions in nuisance space"),
    )
    for label, field, detail in boschloo:
        cap = _value(capability, f"_BOSCHLOO_{field}", int)
        lines.append(f"| Boschloo {label.lower()} | `{cap:,}` | {detail} |")
    tolerance = _value(capability, "_BOSCHLOO_ENDPOINT_EXCESS", Fraction)
    lines.append(
        f"| Boschloo finite endpoint excess | `{tolerance}` OR units | "
        "absolute outward bound, including binary64 rounding |"
    )
    return "\n".join(lines)


def render_fixed_margin_guidance(root: Path) -> str:
    capability = _capability(root)
    prepare = _value(capability, "_PREPARE_MAX_WIDTH", int)
    ordered = _value(capability, "_HULL_MAX_WIDTH", int)
    return (
        "The fixed-margin support width is "
        "`min(events, n1) - max(0, events - n0) + 1`.\n"
        f"`conditional` and `midp` refuse widths above {prepare:,}. "
        f"`minlike` and `blaker`\n"
        f"refuse widths above {ordered:,}. Both width limits raise `NumericalError`\n"
        "before support preparation. The ordered-hull evaluation budget can also\n"
        "refuse a narrower call. On supports larger than two points, unresolved\n"
        "rank comparisons can leave a wider enclosure than the refinement target."
    )


def _read_evidence(root: Path) -> tuple[list[dict[str, Any]], str]:
    """Read and validate the version-stamped timing evidence schema."""
    payload = json.loads((root / EVIDENCE).read_text(encoding="utf-8"))
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValueError("timing evidence must be a schema-version 1 JSON object")
    methodology = payload.get("measurement_method")
    rows = payload.get("rows")
    if not isinstance(methodology, str) or not methodology:
        raise ValueError("timing evidence must provide a measurement_method")
    if not isinstance(rows, list) or not rows:
        raise ValueError("timing evidence must provide one or more rows")

    required = (
        "table",
        "method",
        "seconds",
        "outcome",
        "package_version",
        "git_commit",
        "python_version",
        "platform",
        "date",
        "measurement_kind",
    )
    validated: list[dict[str, Any]] = []
    stamp: tuple[str, str, str, str, str] | None = None
    for index, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError(f"timing row {index} is not an object")
        missing = [key for key in required if key not in row]
        if missing:
            raise ValueError(f"timing row {index} is missing {', '.join(missing)}")
        if not all(
            isinstance(row[key], str) and row[key]
            for key in required
            if key != "seconds"
        ):
            raise ValueError(f"timing row {index} has an empty text field")
        seconds = row["seconds"]
        if seconds is not None and (
            isinstance(seconds, bool)
            or not isinstance(seconds, int | float)
            or seconds < 0
        ):
            raise ValueError(f"timing row {index} has an invalid seconds value")
        if not isinstance(row["git_commit"], str) or len(row["git_commit"]) != 40:
            raise ValueError(f"timing row {index} must carry a full git commit")
        try:
            dt.date.fromisoformat(row["date"])
        except ValueError as exc:
            raise ValueError(f"timing row {index} has an invalid date") from exc
        current_stamp = tuple(
            row[key]
            for key in (
                "package_version",
                "git_commit",
                "python_version",
                "platform",
                "date",
            )
        )
        if stamp is None:
            stamp = current_stamp
        elif current_stamp != stamp:
            raise ValueError("timing rows must share one package/environment stamp")
        validated.append(row)
    return validated, methodology


def _format_seconds(value: int | float | None) -> str:
    """Format a measured duration while preserving a recorded non-run row."""
    return "not rerun" if value is None else f"{value:.6g}"


def render_timings(root: Path) -> str:
    """Render the timing table from committed clean-wheel evidence."""
    rows, methodology = _read_evidence(root)
    first = rows[0]
    version = runpy.run_path(str(root / "src/exactcis/__about__.py"))["__version__"]
    if first["package_version"] != version:
        raise ValueError("timing evidence must match this candidate version")
    header = (
        f"Measured on `exactcis=={first['package_version']}` at "
        f"`{first['git_commit'][:7]}` with Python {first['python_version']} on "
        f"{first['platform']} ({first['date']}). {methodology}"
    )
    lines = [
        header,
        "",
        "| Table / support width | method | seconds | outcome |",
        "|---|---|---:|---|",
    ]
    for row in rows:
        lines.append(
            "| "
            f"`{row['table']}` | `{row['method']}` | "
            f"{_format_seconds(row['seconds'])} | {row['outcome']} |"
        )
    return "\n".join(lines)


def _replace_block(text: str, start: str, end: str, rendered: str) -> str:
    """Replace the marker-bounded generated block or fail closed."""
    before, separator, remainder = text.partition(start)
    if not separator:
        raise ValueError(f"missing marker {start}")
    _, separator, after = remainder.partition(end)
    if not separator:
        raise ValueError(f"missing marker {end}")
    return f"{before}{start}\n{rendered}\n{end}{after}"


def expected_document(root: Path) -> str:
    """Return the methods document with refreshed operational guidance."""
    current = (root / DOC).read_text(encoding="utf-8")
    with_limits = _replace_block(current, LIMITS_START, LIMITS_END, render_limits(root))
    with_timings = _replace_block(
        with_limits, TIMINGS_START, TIMINGS_END, render_timings(root)
    )
    return _replace_block(with_timings, RUNTIME_START, RUNTIME_END, CONDITIONAL_RUNTIME)


def main(root: Path, *, write: bool = False) -> int:
    """Check or write shared guidance, capability and timing blocks."""
    root = root.resolve()
    try:
        guidance = render_fixed_margin_guidance(root)
        expected = {DOC: expected_document(root)}
        for path in GUIDANCE:
            current = (root / path).read_text(encoding="utf-8")
            expected[path] = _replace_block(
                current, GUIDANCE_START, GUIDANCE_END, guidance
            )
        for path, rendered in expected.items():
            if write:
                (root / path).write_text(rendered, encoding="utf-8")
            elif (root / path).read_text(encoding="utf-8") != rendered:
                print(f"ERROR: {path} differs from generated capability evidence")
                return 1
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"ERROR: {exc}")
        return 1
    print("OK: capability, timing and fixed-margin guidance match canonical evidence")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    arguments = parser.parse_args()
    raise SystemExit(main(ROOT, write=arguments.write))
