"""Compare the checked Boschloo reference's fixed-null path with the U1 oracle."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from dataclasses import asdict
from pathlib import Path

from tests.unconditional import _lane_comparison, _oracle, _replay
from tools import check_boschloo_reference

ROOT = _replay.ROOT
PACKET = _replay.FIXTURE_DIRECTORY / "qualification_v1.json"
sys.path.insert(0, str(ROOT / "formal/tools"))

import metered_polynomial as polynomial  # noqa: E402
import metered_root as root  # noqa: E402
import resource_model as resources  # noqa: E402
from metered_boschloo_polynomials import Model  # noqa: E402

LIMITS = root.Limits(arithmetic=polynomial.MeterLimits(max_coefficients=200_000))


def compare_case(row: dict, limits: root.Limits = LIMITS) -> root.Decision:
    """Compare the expanded mask, every exact coefficient and the side decision."""
    n1, n0 = row["n1"], row["n0"]
    a, c = row["observed"]
    odds = _replay.rational(row["effect"])
    compact = _replay.rational(row["compact_effect"])
    level = _replay.rational(row["side_level"])
    direction = row["direction"]
    case = f"groups={(n1, n0)} observed={(a, c)} odds={odds} {direction=} {level=}"
    if compact != odds / (1 + odds):
        raise ValueError(f"compact effect mismatch for {case}")

    meter = root.Meter(limits)
    model = Model((a, n1 - a, c, n0 - c), level, meter)
    mask = tuple(
        polynomial.value(term, compact, meter) <= 0
        for term in model.comparisons(direction)
    )
    selected = tuple(
        outcome for outcome, included in zip(model.outcomes, mask) if included
    )
    reference_mask = tuple(tuple(outcome) for outcome in row["mask"])
    if selected != reference_mask:
        raise ValueError(f"inclusive ordering mask mismatch for {case}")

    actual = polynomial.trim(
        tuple(polynomial.value(term, compact, meter) for term in model.objective(mask))
    )
    # The frozen generator chooses the raw list length as compactification
    # degree. The highest beta power is n1, so that length is n1 + 1 even
    # when leading coefficients cancel. This multiplier is positive at
    # every finite odds value covered by the packet.
    scale = (1 - compact) ** (n1 + 1)
    expected = polynomial.trim(
        tuple(
            value * scale
            for value in _oracle.threshold_coefficients(
                n1, n0, reference_mask, odds, level
            )
        )
    )
    if actual != expected:
        raise ValueError(f"signed threshold coefficient mismatch for {case}")

    _, decision = root.generate_with_meter(actual, meter)
    if row["projected_event"] != ("accepted" if decision.accepted else "rejected"):
        raise ValueError(f"closed-domain threshold decision mismatch for {case}")
    return decision


def compare_packet(path: Path) -> dict:
    errors = check_boschloo_reference.check()
    if errors:
        raise ValueError("\n".join(errors))
    packet = _lane_comparison.read_packet(path)
    _lane_comparison.verify_packet(packet)

    counts: Counter[str] = Counter()
    maximum: Counter[str] = Counter()
    refusals = []
    for row in packet["results"]:
        try:
            decision = compare_case(row)
        except (
            resources.ResourceRefusal,
            resources.ShapeRefusal,
            polynomial.ResourceLimit,
            root.BudgetRefusal,
        ) as error:
            refusals.append(
                {
                    "input_sha256": row["input_sha256"],
                    "kind": type(error).__name__,
                    "reason": str(error),
                }
            )
            continue
        counts["accepted" if decision.accepted else "rejected"] += 1
        maximum |= Counter(asdict(decision.state.resources.used))

    manifest = ROOT / "formal" / check_boschloo_reference.MANIFEST
    return {
        "scope": "repository fixed-null correspondence on the finite U1 corpus",
        "packet_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "checker_source_manifest_sha256": hashlib.sha256(
            manifest.read_bytes()
        ).hexdigest(),
        "limits": asdict(LIMITS),
        "observations": len(packet["results"]),
        "accepted": counts["accepted"],
        "rejected": counts["rejected"],
        "refusals": refusals,
        "maximum_success_usage": {name: maximum[name] for name in resources.DIMENSIONS},
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=PACKET)
    args = parser.parse_args()
    report = compare_packet(args.packet)
    print(json.dumps(report, indent=2, sort_keys=True))
    return int(bool(report["refusals"]))


if __name__ == "__main__":
    raise SystemExit(main())
