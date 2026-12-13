"""Narrow tests for reviewed high-entropy provenance exceptions."""

from __future__ import annotations

from pathlib import Path

import pytest

ROOT = Path(__file__).parents[1]

if not (ROOT / "tools").is_dir():
    pytest.skip("tools/ not shipped in the public sdist", allow_module_level=True)

from tools import check_history_secrets as history_gate  # noqa: E402


def test_timing_evidence_wheel_checksum_allowlist_is_exact() -> None:
    path = "tools/timing_evidence.json"
    known = f'  "wheel_sha256": "{history_gate.TIMING_EVIDENCE_WHEEL_SHA256}",'
    unknown = f'  "wheel_sha256": "{"0" * 64}",'

    assert history_gate._allowed_reference_revision(path, known)
    assert not history_gate._allowed_reference_revision(path, unknown)
    tool = "tools/check_history_secrets.py"
    line = f'"{history_gate.CANDIDATE_WHEEL}",'
    assert history_gate._allowed_reference_revision(tool, line)
    assert not history_gate._allowed_reference_revision(path, line)
    assert not history_gate._allowed_reference_revision(tool, line.replace("d", "e"))


@pytest.mark.parametrize(
    ("path", "line"),
    (
        (
            "replication/jss_package_paper.py",
            f'RELEASE_COMMIT = "{history_gate.PUBLIC_RELEASE_1_1_2_SHA}"',
        ),
        (
            "tests/test_jss_replication.py",
            f'"commit": "{history_gate.PUBLIC_RELEASE_1_1_2_SHA}",',
        ),
    ),
)
def test_jss_release_provenance_allowlist_is_exact(path: str, line: str) -> None:
    unknown = line.replace(history_gate.PUBLIC_RELEASE_1_1_2_SHA, "0" * 40)

    assert history_gate._allowed_reference_revision(path, line)
    assert not history_gate._allowed_reference_revision(path, unknown)
    tool = "tools/check_history_secrets.py"
    line = f'"{history_gate.CANDIDATE_WHEEL}",'
    assert history_gate._allowed_reference_revision(tool, line)
    assert not history_gate._allowed_reference_revision(path, line)
    assert not history_gate._allowed_reference_revision(tool, line.replace("d", "e"))
    assert not history_gate._allowed_reference_revision("replication/other.py", line)


def test_shallow_repository_is_rejected_before_scanning(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def shallow_state(*arguments: str, text: bool = True) -> str:
        assert arguments == ("rev-parse", "--is-shallow-repository")
        assert text
        return "true\n"

    monkeypatch.setattr(history_gate, "_git", shallow_state)
    monkeypatch.setattr(
        history_gate,
        "_current_tree_errors",
        lambda: pytest.fail("secret scan started before the clone premise check"),
    )

    assert history_gate.main() == 1
    output = capsys.readouterr().out
    assert "full Git clone" in output
    assert "fetch-depth: 0" in output


def test_generated_oracle_allowlist_rejects_changed_content_and_paths() -> None:
    for path in history_gate.ORACLE_PACKET_LINE_DIGESTS:
        line = (history_gate.ROOT / path).read_text().rstrip("\n")
        assert history_gate._allowed_reference_revision(path, line)
        assert not history_gate._allowed_reference_revision("other.json", line)
        assert not history_gate._allowed_reference_revision(path, line + "altered")
        data = (history_gate.ROOT / path).read_bytes()
        assert history_gate._reviewed_packet_data(path, data)
        assert not history_gate._reviewed_packet_data("other.json", data)
        assert not history_gate._reviewed_packet_data(path, data + b"\n")
        assert not history_gate._reviewed_packet_data(path, data[:-1] + b" \n")


def test_reviewed_packet_prefilter_scans_changed_bytes_and_unreviewed_paths(
    tmp_path, monkeypatch
):
    import hashlib
    import json
    import subprocess

    pytest.importorskip("detect_secrets")
    # Deliberately synthetic detector input, built at runtime; no credential.
    value = hashlib.sha256(b"public detector control").hexdigest()
    data = (json.dumps({"sample": value}) + "\n").encode()
    reviewed = tmp_path / "reviewed.json"
    ordinary = tmp_path / "ordinary.json"
    reviewed.write_bytes(data)
    ordinary.write_bytes(data)
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(
        ["git", "add", "reviewed.json", "ordinary.json"], cwd=tmp_path, check=True
    )
    monkeypatch.setattr(history_gate, "ROOT", tmp_path)
    monkeypatch.setattr(
        history_gate,
        "ORACLE_PACKET_LINE_DIGESTS",
        {"reviewed.json": hashlib.sha256(data[:-1]).hexdigest()},
    )
    errors = history_gate._current_tree_errors()
    assert any("ordinary.json" in error for error in errors)
    assert not any("reviewed.json" in error for error in errors)
    reviewed.write_bytes(data[:-1] + b" \n")
    errors = history_gate._current_tree_errors()
    assert any("reviewed.json" in error for error in errors)


def test_reference_metadata_allowance_is_whole_file_and_path_exact() -> None:
    for path in history_gate.REFERENCE_METADATA_DIGESTS:
        data = (history_gate.ROOT / path).read_bytes()
        assert history_gate._reviewed_metadata_data(path, data)
        assert history_gate._reviewed_custody_data(path, data)
        assert not history_gate._reviewed_metadata_data("other.json", data)
        assert not history_gate._reviewed_metadata_data(path, data + b" ")


def test_reference_metadata_survives_autocrlf_checkout(tmp_path: Path) -> None:
    """Exercise Git's actual Windows-style checkout without relaxing custody."""
    import subprocess

    originals = {
        path: (ROOT / path).read_bytes()
        for path in history_gate.REFERENCE_METADATA_DIGESTS
    }
    (tmp_path / ".gitattributes").write_bytes((ROOT / ".gitattributes").read_bytes())
    for path, data in originals.items():
        target = tmp_path / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    commands = [
        ["git", "init", "-q"],
        ["git", "-c", "core.autocrlf=true", "add", ".gitattributes", *originals],
    ]
    for command in commands:
        subprocess.run(command, cwd=tmp_path, check=True, capture_output=True)
    for path in originals:
        (tmp_path / path).write_bytes(b"changed\n")
    subprocess.run(
        ["git", "-c", "core.autocrlf=true", "checkout-index", "--all", "--force"],
        cwd=tmp_path,
        check=True,
        capture_output=True,
    )
    for path, expected in originals.items():
        actual = (tmp_path / path).read_bytes()
        assert actual == expected
        assert history_gate._reviewed_metadata_data(path, actual)
        assert not history_gate._reviewed_metadata_data(
            path, actual.replace(b"\n", b"\r\n")
        )


def test_metadata_prefilter_preserves_real_detector_on_changed_bytes(
    tmp_path, monkeypatch
):
    import hashlib
    import json
    import subprocess

    pytest.importorskip("detect_secrets")
    value = hashlib.sha256(b"public metadata detector control").hexdigest()
    data = (json.dumps({"dependency": value}, indent=2) + "\n").encode()
    reviewed = tmp_path / "reviewed.json"
    ordinary = tmp_path / "ordinary.json"
    reviewed.write_bytes(data)
    ordinary.write_bytes(data)
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(
        ["git", "add", "reviewed.json", "ordinary.json"], cwd=tmp_path, check=True
    )
    monkeypatch.setattr(history_gate, "ROOT", tmp_path)
    monkeypatch.setattr(history_gate, "ORACLE_PACKET_LINE_DIGESTS", {})
    monkeypatch.setattr(
        history_gate,
        "REFERENCE_METADATA_DIGESTS",
        {"reviewed.json": hashlib.sha256(data).hexdigest()},
    )
    errors = history_gate._current_tree_errors()
    assert any("ordinary.json" in error for error in errors)
    assert not any("reviewed.json" in error for error in errors)
    reviewed.write_bytes(data + b" ")
    errors = history_gate._current_tree_errors()
    assert any("reviewed.json" in error for error in errors)
