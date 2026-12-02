"""Regressions in the repository-only F0 source and audit boundary."""

from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from exactcis.estimands.registry import method_registry

ROOT = Path(__file__).resolve().parents[1]
pytestmark = pytest.mark.skipif(
    not (ROOT / "formal").is_dir(), reason="repository-only Lean foundations"
)

if (ROOT / "formal").is_dir():
    from tools import check_boschloo_reference as boschloo
    from tools import check_formal_foundations as foundations


def test_foundations_and_production_cover_the_public_method_registry() -> None:
    assert foundations.check() == []
    assert foundations.check_fnch() == []
    assert foundations.check_production() == []
    assert foundations.check_production_correspondence() == []
    inventory = foundations.read_json(ROOT / "formal/contracts.json")
    inventoried = {
        key for row in inventory["contracts"] for key in row["registry_method_keys"]
    }
    assert inventoried | {"boschloo"} == {spec.method_key for spec in method_registry()}


def test_foundation_bytes_are_pinned_separately(tmp_path: Path) -> None:
    formal = tmp_path / "formal"
    shutil.copytree(
        ROOT / "formal",
        formal,
        ignore=shutil.ignore_patterns(".lake", "__pycache__"),
    )
    relative = "ExactCIs/KoopmanNam.lean"
    with (formal / relative).open("a", encoding="utf-8") as handle:
        handle.write("\n-- changed\n")
    assert boschloo.check(tmp_path) == []
    assert foundations.check(tmp_path) == [f"F0 source bytes differ: {relative}"]
    assert not boschloo.path_allowed(relative)


def test_production_correspondence_rejects_changed_python_bytes(tmp_path: Path) -> None:
    manifest = ROOT / "formal/production-correspondence.json"
    record = foundations.read_json(manifest)
    for relative in (*record["sha256"], "formal/production-correspondence.json"):
        target = tmp_path / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, target)

    path = "src/exactcis/_unconditional/fixed_null.py"
    with (tmp_path / path).open("a", encoding="utf-8") as source:
        source.write("\n# unreviewed candidate change\n")

    assert foundations.check_production_correspondence(tmp_path) == [
        f"production correspondence source bytes differ: {path}"
    ]


@pytest.mark.parametrize(
    ("report", "accepted"),
    [
        ("'a' does not depend on any axioms\n", True),
        ("'a' depends on axioms: [propext, Classical.choice, Quot.sound]\n", True),
        ("'a' depends on axioms: [propext, sorryAx]\n", False),
        ("'b' does not depend on any axioms\n", False),
        (
            "'a' does not depend on any axioms\n'a' does not depend on any axioms\n",
            False,
        ),
        ("", False),
    ],
)
def test_audit_report_rejects_missing_or_unapproved_evidence(
    report: str, accepted: bool
) -> None:
    assert (foundations.check_axioms(report, {"a"}) == []) is accepted
