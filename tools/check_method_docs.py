#!/usr/bin/env python3
"""Verify that the rendered method table exactly matches the registry."""

from __future__ import annotations

import argparse
from pathlib import Path

from exactcis import compute_or_with_policy, compute_rr_with_policy
from exactcis.estimands import (
    Design,
    Estimand,
    MethodSpec,
    get_method_spec,
    method_registry,
)

ROOT = Path(__file__).resolve().parents[1]
DOC = Path("docs_md/methods.md")
START = "<!-- exactcis-method-table:start -->"
END = "<!-- exactcis-method-table:end -->"
SELECTION_START = "<!-- exactcis-selection:start -->"
SELECTION_END = "<!-- exactcis-selection:end -->"
SPARSE_START = "<!-- exactcis-sparse:start -->"
SPARSE_END = "<!-- exactcis-sparse:end -->"
SPARSE = (
    "### Choosing a method for sparse counts\n"
    "\n"
    "| Situation | Recommendation |\n"
    "|---|---|\n"
    "| Fixed margins | Use `conditional` for central exact limits. Consider "
    "`minlike` or `blaker` for ordered hulls. Mid-P can undercover. |\n"
    "| Independent-binomial OR with rare events | Request `boschloo` explicitly "
    "for a bounded unconditional exact hull. The default `wald` is approximate. "
    "A refusal does not trigger a fallback. |\n"
    "| Independent-binomial risk or prevalence ratio | Prefer `score_rr` to "
    "`wald_rr` for sparse counts. Both use approximations. |\n"
    "| Empty outcome column with two positive group totals | Direct "
    "`exact_ci_boschloo` and the four direct fixed-margin OR intervals return "
    "`(0, inf)` under their respective designs. Both Wald OR calls and "
    "`compute_or_with_policy` raise `NonIdentifiableError`. |\n"
    "\n"
    "A full interval gives no information about the odds ratio. The policy API\n"
    "also requires a point estimate, which is undefined in this case."
)
DESIGN_ORDER = {design: index for index, design in enumerate(Design)}


def effect_measure(spec: MethodSpec) -> str:
    if spec.estimand is Estimand.RR:
        return (
            "prevalence ratio"
            if spec.design is Design.CROSS_SECTIONAL
            else "risk ratio"
        )
    if spec.design is Design.CROSS_SECTIONAL:
        return "prevalence odds ratio"
    if spec.design in {Design.STRATIFIED_CASE_CONTROL, Design.STRATIFIED_COHORT}:
        return "common odds ratio"
    return "odds ratio"


def render_table() -> str:
    """Render the canonical registry as the documented nine-column table."""
    lines = [
        (
            "| design | effect measure | method key | construction | status | "
            "point estimator | interval/test type | coverage/calibration statement | "
            "principal limitations |"
        ),
        "|---|---|---|---|---|---|---|---|---|",
    ]
    registry = method_registry()
    source_order = {id(item): index for index, item in enumerate(registry)}
    ordered = sorted(
        registry,
        key=lambda item: (
            DESIGN_ORDER[item.design],
            0 if item.estimand is Estimand.OR else 1,
            source_order[id(item)],
        ),
    )
    for item in ordered:
        cells = (
            item.design.value,
            effect_measure(item),
            f"`{item.method_key}`",
            item.construction,
            item.status,
            item.point_estimator,
            item.interval_type,
            item.calibration,
            item.limitations,
        )
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines)


def render_selection() -> str:
    table = (12, 5, 8, 10)
    rows = [
        "| Sampling design | Effect measure | Default policy method |",
        "|---|---|---|",
    ]
    for result in (
        compute_or_with_policy(*table, design=Design.CASE_CONTROL_FIXED_MARGIN),
        compute_or_with_policy(*table, design=Design.COHORT_BINOMIAL),
        compute_or_with_policy(*table, design=Design.CROSS_SECTIONAL),
        compute_rr_with_policy(*table, design=Design.COHORT_BINOMIAL),
        compute_rr_with_policy(*table, design=Design.CROSS_SECTIONAL),
    ):
        spec = get_method_spec(result.design, result.estimand, result.method)
        rows.append(
            f"| {result.design.value} | {effect_measure(spec)} | `{result.method}` |"
        )
    return "\n".join(rows)


def replace_block(text: str, start: str, end: str, rendered: str) -> str:
    before, separator, remainder = text.partition(start)
    if not separator:
        raise ValueError(f"missing marker {start}")
    _, separator, after = remainder.partition(end)
    if not separator:
        raise ValueError(f"missing marker {end}")
    return f"{before}{start}\n{rendered}\n{end}{after}"


def main(root: Path, *, write: bool = False) -> int:
    """Check or write the generated method table beneath ``root``."""
    root = root.resolve()
    document = root / DOC
    current = document.read_text(encoding="utf-8")
    expected = replace_block(current, START, END, render_table())
    expected = replace_block(expected, SPARSE_START, SPARSE_END, SPARSE)
    expected = replace_block(
        expected, SELECTION_START, SELECTION_END, render_selection()
    )
    if write:
        document.write_text(expected, encoding="utf-8")
        print(f"updated {DOC}")
        return 0
    if current != expected:
        print("ERROR: docs_md/methods.md differs from the canonical method registry")
        return 1
    print("OK: method documentation matches the registry")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--write", action="store_true")
    arguments = parser.parse_args()
    raise SystemExit(main(arguments.root, write=arguments.write))
