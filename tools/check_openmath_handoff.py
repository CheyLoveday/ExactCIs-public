"""Check the Lean handoff constants against the frozen installed trace."""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path

from tools.check_formal_foundations import AXIOM_COMMAND, check_axioms

ROOT = Path(__file__).resolve().parents[1]
TRACE = ROOT / "tests/references/unconditional/production_trace_v1.json"
FIRST_PASS = ROOT / "formal/handoff/FirstPass.lean"
CELL = "00110001100"


def _lean_rational(value: Fraction) -> str:
    return f"{value.numerator} / {value.denominator}"


def _fixture_definitions() -> str:
    trace = json.loads(TRACE.read_bytes())
    record = trace["records"][0]
    certificate = record["certificate"]
    exact = record["exact_hull"]
    alpha = Fraction.from_float(float.fromhex(trace["alpha_hex"]))
    if (
        trace["design"] != "cohort_binomial"
        or record["table"] != [1, 0, 0, 2]
        or certificate["full"]
        or exact["kind"] != "hull"
        or exact["inner"][1] != "1"
        or exact["outer"][1] != "1"
        or record["binary64"][1] != "inf"
        or alpha != Fraction(trace["alpha_rational"])
    ):
        raise ValueError("The selected handoff input or structural endpoint changed")
    cell = next(item for item in certificate["cells"] if item["path"] == CELL)
    rejection = cell["rejection"]
    if rejection["direction"] != "greater":
        raise ValueError("The selected rejection direction changed")

    outer = Fraction(exact["outer"][0])
    inner = Fraction(exact["inner"][0])
    outer_odds = outer / (1 - outer)
    inner_odds = inner / (1 - inner)
    endpoint = float.fromhex(record["binary64"][0])
    returned = Fraction.from_float(endpoint)
    inward = Fraction.from_float(math.nextafter(endpoint, math.inf))
    if not returned <= outer_odds < inward:
        raise ValueError("The one-step inward binary64 control is invalid")

    paths = [json.dumps(item["path"]) for item in certificate["cells"]]
    effect_paths = ",\n    ".join(
        ", ".join(paths[i : i + 6]) for i in range(0, len(paths), 6)
    )
    cover = json.dumps(rejection["cover"])
    anchors = ", ".join(
        _lean_rational(Fraction(point)) for point in certificate["anchors"]
    )
    side_level = alpha / 2
    tolerance = Fraction(trace["endpoint_excess"])
    return "\n".join(
        [
            "def effectPaths : List (List Bool) :=",
            f"  [{effect_paths}].map path",
            f'def selectedCell : List Bool := path "{CELL}"',
            f"def nuisanceCover : List (List Bool) := {cover}.map path",
            f"def sideNumerator : ℤ := {side_level.numerator}",
            f"def sideDenominator : ℤ := {side_level.denominator}",
            f"def finiteAnchors : List ℚ := [{anchors}]",
            f"def outerOdds : ℚ := {_lean_rational(outer_odds)}",
            f"def innerOdds : ℚ := {_lean_rational(inner_odds)}",
            f"def returnedLower : ℚ := {_lean_rational(returned)}",
            f"def endpointExcess : ℚ := {_lean_rational(tolerance)}",
        ]
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms", type=Path, help="Lean first-pass axiom transcript")
    args = parser.parse_args()
    source = FIRST_PASS.read_text(encoding="utf-8")
    literals = source.split("-- BEGIN installed fixture\n", 1)[1].split(
        "\n-- END installed fixture", 1
    )[0]
    if literals != _fixture_definitions():
        raise SystemExit("Lean handoff literals differ from the frozen trace")
    if args.axioms:
        audited = set(AXIOM_COMMAND.findall(source))
        if not audited:
            raise SystemExit("The handoff axiom inventory is empty")
        errors = check_axioms(args.axioms.read_text(encoding="utf-8"), audited)
        if errors:
            raise SystemExit("\n".join(errors))
    print("Open Math handoff fixture and one-step inward control passed")


if __name__ == "__main__":
    main()
