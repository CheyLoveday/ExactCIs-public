#!/usr/bin/env python3
"""Compare the public differential corpus in two isolated installations."""

from __future__ import annotations

import argparse
import json
import math
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

_CORPUS_SCRIPT = Path(__file__).with_name("public_api_identity.py")
_SCORE_INTERVAL = "ci_score_rr_large_anchor"
_SCORE_POLICY = "compute_rr_with_policy_score"
# The absolute/relative log-space root tolerance in the legacy comparison.
_LEGACY_SCORE_LOG_TOL = 2e-12


def _capture(interpreter: Path, output: Path) -> dict[str, object]:
    """Run the public-only corpus under one installed package interpreter."""
    completed = subprocess.run(
        [str(interpreter), str(_CORPUS_SCRIPT), "--json", str(output)],
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if completed.returncode:
        raise RuntimeError(
            f"public API corpus failed under {interpreter}:\n{completed.stdout}"
        )
    payload = json.loads(output.read_text(encoding="utf-8"))
    if not isinstance(payload, dict):
        raise TypeError(f"public API corpus from {interpreter} was not a JSON object")
    return payload


def assert_byte_identical(
    candidate: dict[str, object],
    reference: dict[str, object],
    *,
    reference_version: str = "1.1.0",
    allow_score_refinement: bool = False,
) -> None:
    """Require exact results, with an explicit option for refined score limits."""
    if reference.get("package_version") != reference_version:
        raise AssertionError(
            f"reference interpreter did not report exactcis {reference_version}: "
            f"{reference.get('package_version')!r}"
        )
    candidate_calls = candidate.get("calls")
    reference_calls = reference.get("calls")
    if candidate_calls == reference_calls:
        return
    if (
        allow_score_refinement
        and isinstance(candidate_calls, list)
        and isinstance(reference_calls, list)
        and len(candidate_calls) == len(reference_calls)
        and all(
            actual == expected or _score_matches(actual, expected)
            for actual, expected in zip(candidate_calls, reference_calls)
        )
    ):
        return
    raise AssertionError(
        "public API differential corpus differs from installed "
        f"exactcis=={reference_version}\n"
        f"candidate:\n{json.dumps(candidate_calls, indent=2, sort_keys=True)}\n"
        f"reference:\n{json.dumps(reference_calls, indent=2, sort_keys=True)}"
    )


def _score_matches(actual: object, expected: object) -> bool:
    if not isinstance(actual, dict) or not isinstance(expected, dict):
        return False
    if actual.keys() != expected.keys():
        return False
    name = expected.get("name")
    if name not in (_SCORE_INTERVAL, _SCORE_POLICY) or actual.get("name") != name:
        return False
    if {**actual, "result": None} != {**expected, "result": None}:
        return False
    a, b = actual.get("result"), expected.get("result")
    if name == _SCORE_POLICY:
        if not isinstance(a, dict) or not isinstance(b, dict):
            return False
        if {**a, "lower": None, "upper": None} != {**b, "lower": None, "upper": None}:
            return False
        a, b = [a.get("lower"), a.get("upper")], [b.get("lower"), b.get("upper")]
    if not isinstance(a, list) or not isinstance(b, list) or len(a) != 2 or len(b) != 2:
        return False
    if any(
        not isinstance(item, dict) or item.keys() != {"float_hex"} for item in a + b
    ):
        return False
    try:
        left, right = (float.fromhex(item["float_hex"]) for item in a)
        ref_left, ref_right = (float.fromhex(item["float_hex"]) for item in b)
    except (TypeError, KeyError, ValueError, OverflowError):
        return False
    return (
        0.0 < left < right < math.inf
        and 0.0 < ref_left < ref_right < math.inf
        and all(
            abs(math.log(x) - math.log(y))
            <= _LEGACY_SCORE_LOG_TOL * max(1.0, abs(math.log(y)))
            for x, y in ((left, ref_left), (right, ref_right))
        )
    )


def main(argv: list[str] | None = None) -> int:
    """Compare a candidate package interpreter with one pinned PyPI release."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate-python", type=Path, required=True)
    parser.add_argument("--reference-python", type=Path, required=True)
    parser.add_argument("--reference-version", default="1.1.0")
    parser.add_argument("--allow-score-refinement", action="store_true")
    args = parser.parse_args(argv)

    with TemporaryDirectory(prefix="exactcis-public-api-identity-") as temporary:
        root = Path(temporary)
        candidate = _capture(args.candidate_python, root / "candidate.json")
        reference = _capture(args.reference_python, root / "reference.json")
    assert_byte_identical(
        candidate,
        reference,
        reference_version=args.reference_version,
        allow_score_refinement=args.allow_score_refinement,
    )
    criterion = (
        "matches within the legacy score tolerance; other fields are byte-identical"
        if args.allow_score_refinement
        else "is byte-identical"
    )
    print(
        f"OK: public API corpus {criterion} against exactcis=={args.reference_version}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
