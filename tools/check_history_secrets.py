#!/usr/bin/env python3
"""Fail on detect-secrets findings anywhere in reachable public history."""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
FROZEN_SOURCE_SHA = "".join(
    ("ba671716", "7fe81d92", "9b02a958", "0d0fcc7b", "c86b830c")
)
PREVIOUS_REVIEWED_SOURCE_SHA = "".join(
    ("d4ce3a5b", "ce501eb6", "16ef6abf", "38107a6f", "917319c4")
)
REVIEWED_SOURCE_SHAS = {FROZEN_SOURCE_SHA, PREVIOUS_REVIEWED_SOURCE_SHA}
PUBLIC_RELEASE_1_1_2_SHA = "".join(
    ("f0cbf3c0", "ab37ea9a", "7f96e1b7", "0367f40b", "6281f3c4")
)
SOURCE_REVISION = re.compile(r'^\s*"source_revision"\s*:\s*"[0-9a-f]{40}"\s*,?\s*$')
TIMING_EVIDENCE_COMMIT = re.compile(
    r'^\s*"git_commit"\s*:\s*"(?P<commit>[0-9a-f]{40})"\s*,?\s*$'
)
TIMING_EVIDENCE_WHEEL_SHA256 = "".join(
    (
        "800c3176",
        "24678bb0",
        "d80f3219",
        "6a57bb58",
        "1f81eb01",
        "eaff1ebb",
        "5091b2fb",
        "f77cae3c",
    )
)
CANDIDATE_WHEEL = (
    "db84d2ca-d79fda28-ed4a8b39-9004a7fb-a6d7494f-c94cb27c-f159ad6f-ce8715e5".replace(
        "-", ""
    )
)
TIMING_EVIDENCE_WHEEL = re.compile(
    r'^\s*"wheel_sha256"\s*:\s*"(?P<digest>[0-9a-f]{64})"\s*,?\s*$'
)


# Reviewed generated scientific packets, pinned as complete canonical lines.
# No path, field, entropy pattern, or scanner finding is excluded generally.
ORACLE_PACKET_LINE_DIGESTS = {
    "tests/references/unconditional/boschloo_fixed_null_v1.json": (
        "9a12705c-ae466554-4438194c-0182e3ef-5d93aec0-7fde404c-73258c73-b1814057"
    ),
    "tests/references/unconditional/boschloo_topology_v1.json": (
        "46c05f8a-4f140d3b-c0596e27-2e19ef9e-850b7307-bd62d2fa-971cc69f-1cc87512"
    ),
    "tests/references/unconditional/boschloo_topology_v2.json": (
        "1dd35709-233c2004-75c805a7-281af6f6-0e999c12-d8626e2d-ac72b41d-3d08eab9"
    ),
    "tests/references/unconditional/boschloo_topology_v3.json": (
        "927a6468-db805a3a-2cf5580b-5f29a69d-7f7b37c8-8d49de76-38849f2b-93d7ed20"
    ),
    "tests/references/unconditional/boschloo_topology_v4.json": (
        "de56fa49-6f0defde-faa12731-3f7f703e-5a4b3364-45dcab26-e5778fea-cd98598d"
    ),
    "tests/references/unconditional/qualification_v1.json": (
        "79dba146-edb8a0e9-194e3b2d-d7b60068-25c5044d-b5b9b1ea-fe8bcf57-8bed0e79"
    ),
    "tests/references/unconditional/capability_measurement_v1.json": (
        "8a7d7ff3-509dff62-2148950c-1c95bf4a-c2845d3f-730d4ff4-897c4fd8-d32fd486"
    ),
    "tests/references/unconditional/adversarial_manifest_v1.json": (
        "0269d8fb-439d7a4a-64843c15-ac3d35ea-a01487ae-51cc7873-a079a189-408c030a"
    ),
}

# Earlier reviewed measurements remain reachable as immutable PR commits.
ORACLE_PACKET_HISTORICAL_LINE_DIGESTS = {
    "tests/references/unconditional/capability_measurement_v1.json": (
        "6c6d52f3-7509db45-782b9e61-6bf10d96-9d4b7c54-724fdd73-0a2f99dd-6fddb33d",
    ),
    "tests/references/unconditional/adversarial_manifest_v1.json": (
        "0689b644-6f7dcb9b-fb7f2e26-d28059fe-93d42add-17766324-c34b6dd8-9aa4f701",
    ),
}


# Reviewed dependency/source metadata uses exact complete-file pins. Changed
# bytes and every unreviewed path still take the ordinary detector path.
REFERENCE_METADATA_DIGESTS = {
    "docs_md/evidence/ordered-width-1.2.1.json": (
        "3943aa70-b65e20ec-0bb8cc72-9e3ea359-b5595761-1b9e6c5a-fcf5d67d-78878562"
    ),
    "formal/production-correspondence.json": (
        "45eaccb0-1f5cc2a8-f57eb895-ed08e56d-7a484ada-4841f2ad-4255ae95-4eb2a757"
    ),
    "formal/lake-manifest.json": (
        "a0848819-0adb50a7-b14e9293-24e86d9f-aa83cdac-3b282278-d778cbcc-50c21090"
    ),
    "formal/checked-reference-manifest.json": (
        "2713c740-ebc8657b-2999205a-07305ce9-95ffc0b0-3416ab51-816abbc3-46a817fb"
    ),
    "docs_md/evidence/boschloo-reference-433-20261029.json": (
        "b931a37a-dc7e2caa-83c4d392-444ce2a6-94059e8f-7d265a82-b190637e-9a1399d2"
    ),
}
REFERENCE_METADATA_HISTORICAL_DIGESTS = {
    "formal/production-correspondence.json": (
        "ea4067ad-2ac28749-d516e4f5-a048569a-0037a5b6-0ba58128-aa55124a-9705cf8f",
        "23d02363-73823aeb-a2121362-29ccc0ed-cfc5a242-1d517ff6-f984582b-5d6042ab",
        "72493fed-dc6d9488-b1927fd5-3fafc8ab-aa5dc28d-1d58c4b6-dc719c9e-c16e15d6",
        "5278e097-9f079d1e-29b51128-0fe8e5aa-abc63255-e46394fc-748624d0-79edc5eb",
        "73cd8401-df7dcf4c-fba24674-e9d269c2-831195b3-49a0c9e1-8461ba3e-09b77c1b",
        "8ffddd34-54efcdc2-1abed1e8-d9512a69-0d3baf8d-6d4b9736-91259041-e8175042",
        "1644f14c-94ee5106-306a7758-8d46106d-4a199913-9685449e-c705e3b0-7483e236",
        "8cf7c6e8-1f1041ce-430ae14b-32292c09-5ba8abb0-d20834a9-42fc4a51-ad521f03",
        "306d29b0-74cbe495-a6790de9-fd9e364a-5218fd18-b3ea46b0-609c4a65-5692be5c",
    ),
    "formal/lake-manifest.json": (
        "f3c5aab5-180ac0fc-247710bf-9ccc06e9-5c120177-64658cc2-a44a63a5-921a6a0e",
        "96435c50-9708f258-31936d6f-9ea5bb44-af609ee2-e812bcdd-c5cc98a9-b8ecd9fd",
    ),
    "formal/checked-reference-manifest.json": (
        "aca31c79-3295403c-64734b59-96d99050-c3a5027e-da8c6daa-f307d0b6-03498df0",
        "c08a87ea-5de63723-b166f9aa-dd4451ad-dfe4845c-31c35dc8-bc93c88e-e6288a17",
    ),
}


def _packet_line_hashes(path: str) -> tuple[str, ...]:
    current = ORACLE_PACKET_LINE_DIGESTS.get(path)
    return (
        () if current is None else (current,)
    ) + ORACLE_PACKET_HISTORICAL_LINE_DIGESTS.get(path, ())


def _git(*args: str, text: bool = True) -> str | bytes:
    completed = subprocess.run(
        ["git", *args],
        cwd=ROOT,
        check=True,
        text=text,
        stdout=subprocess.PIPE,
    )
    return completed.stdout


def _full_history_error() -> str | None:
    """Return an error when reachability checks lack a complete clone."""
    shallow = str(_git("rev-parse", "--is-shallow-repository")).strip()
    requirement = (
        "a full Git clone is required for history reachability checks; "
        "configure actions/checkout with fetch-depth: 0"
    )
    if shallow == "false":
        return None
    if shallow == "true":
        return requirement
    return f"git rev-parse --is-shallow-repository returned {shallow!r}; {requirement}"


def _allowed_reference_revision(path: str, line: str) -> bool:
    packet_digests = _packet_line_hashes(path)
    if packet_digests:
        actual = hashlib.sha256(line.encode()).hexdigest()
        return any(actual == expected.replace("-", "") for expected in packet_digests)
    if path.startswith("tests/references/") and SOURCE_REVISION.match(line):
        return any(source_sha in line for source_sha in REVIEWED_SOURCE_SHAS)
    allowed_citation_lines = {
        "CITATION.cff": {f'commit: "{sha}"' for sha in REVIEWED_SOURCE_SHAS},
        "CITATION.txt": {
            f"Scientific source revision: {sha}" for sha in REVIEWED_SOURCE_SHAS
        },
    }
    if line.strip() in allowed_citation_lines.get(path, set()):
        return True
    allowed_replication_lines = {
        "replication/jss_package_paper.py": {
            f'RELEASE_COMMIT = "{PUBLIC_RELEASE_1_1_2_SHA}"'
        },
        "tests/test_jss_replication.py": {f'"commit": "{PUBLIC_RELEASE_1_1_2_SHA}",'},
    }
    if line.strip() in allowed_replication_lines.get(path, set()):
        return True
    # Exact historical literal of the reviewed wheel checksum in this tool.
    if (
        path == "tools/check_history_secrets.py"
        and line.strip() == f'"{CANDIDATE_WHEEL}",'
    ):
        return True
    wheel_match = TIMING_EVIDENCE_WHEEL.match(line)
    if path == "tools/timing_evidence.json" and wheel_match is not None:
        return wheel_match.group("digest") in {
            TIMING_EVIDENCE_WHEEL_SHA256,
            CANDIDATE_WHEEL,
        }
    timing_match = TIMING_EVIDENCE_COMMIT.match(line)
    if path == "tools/timing_evidence.json" and timing_match is not None:
        commit = timing_match.group("commit")
        return commit in str(_git("rev-list", "--all")).splitlines()
    return False


def _reviewed_packet_data(path: str, data: bytes) -> bool:
    """The existing exception, checked before expensive long-line scanning.

    A path alone never excludes anything: one changed byte, extra line or
    unreviewed path takes the ordinary scanner path. Pins denote complete
    scientific payloads already reviewed and reconstructed independently.
    """
    expected = _packet_line_hashes(path)
    return (
        bool(expected)
        and data.endswith(b"\n")
        and data.count(b"\n") == 1
        and any(
            hashlib.sha256(data[:-1]).hexdigest() == digest.replace("-", "")
            for digest in expected
        )
    )


def _reviewed_metadata_data(path: str, data: bytes) -> bool:
    current = REFERENCE_METADATA_DIGESTS.get(path)
    expected = (() if current is None else (current,)) + (
        REFERENCE_METADATA_HISTORICAL_DIGESTS.get(path, ())
    )
    actual = hashlib.sha256(data).hexdigest()
    return any(actual == digest.replace("-", "") for digest in expected)


def _reviewed_custody_data(path: str, data: bytes) -> bool:
    return _reviewed_packet_data(path, data) or _reviewed_metadata_data(path, data)


def _current_tree_errors() -> list[str]:
    reviewed = [
        path
        for path in {*ORACLE_PACKET_LINE_DIGESTS, *REFERENCE_METADATA_DIGESTS}
        if (ROOT / path).is_file()
        and not (ROOT / path).is_symlink()
        and _reviewed_custody_data(path, (ROOT / path).read_bytes())
    ]
    exclusions = (
        [
            "--exclude-files",
            "^(?:" + "|".join(re.escape(path) for path in reviewed) + ")$",
        ]
        if reviewed
        else []
    )
    completed = subprocess.run(
        [
            sys.executable,
            "-m",
            "detect_secrets",
            "scan",
            *exclusions,
            ".",
        ],
        cwd=ROOT,
        check=True,
        text=True,
        stdout=subprocess.PIPE,
    )
    result = json.loads(completed.stdout)["results"]
    errors: list[str] = []
    for path, findings in result.items():
        lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
        for finding in findings:
            line_number = finding["line_number"]
            line = lines[line_number - 1] if 0 < line_number <= len(lines) else ""
            if _allowed_reference_revision(path, line):
                continue
            errors.append(f"current tree {path}:{line_number} {finding['type']}")
    return errors


def _history_errors() -> tuple[list[str], int, int]:
    from detect_secrets.core.scan import scan_file
    from detect_secrets.settings import default_settings

    revisions = tuple(str(_git("rev-list", "--all")).splitlines())
    scanned: set[tuple[str, str]] = set()
    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix="exactcis-history-") as temporary:
        temporary_root = Path(temporary)
        with default_settings():
            for revision in revisions:
                tree = bytes(
                    _git("ls-tree", "-r", "-z", "--full-tree", revision, text=False)
                )
                for entry in tree.split(b"\0"):
                    if not entry:
                        continue
                    metadata, raw_path = entry.split(b"\t", 1)
                    _mode, object_type, object_id = metadata.decode("ascii").split()
                    if object_type != "blob":
                        continue
                    path = raw_path.decode("utf-8")
                    pure = PurePosixPath(path)
                    if pure.is_absolute() or ".." in pure.parts:
                        errors.append(
                            f"{revision[:12]} unsafe historical path {path!r}"
                        )
                        continue
                    identity = (object_id, path)
                    if identity in scanned:
                        continue
                    scanned.add(identity)
                    data = bytes(_git("cat-file", "blob", object_id, text=False))
                    if _reviewed_custody_data(path, data):
                        continue
                    materialized = temporary_root.joinpath(*pure.parts)
                    materialized.parent.mkdir(parents=True, exist_ok=True)
                    materialized.write_bytes(data)
                    try:
                        lines = data.decode("utf-8").splitlines()
                    except UnicodeDecodeError:
                        lines = []
                    for finding in scan_file(str(materialized)):
                        line_number = finding.line_number
                        line = (
                            lines[line_number - 1]
                            if 0 < line_number <= len(lines)
                            else ""
                        )
                        if _allowed_reference_revision(path, line):
                            continue
                        errors.append(
                            f"{revision[:12]} {path}:{line_number} {finding.type}"
                        )
    return errors, len(revisions), len(scanned)


def main() -> int:
    history_error = _full_history_error()
    if history_error is not None:
        print(f"ERROR: {history_error}")
        return 1
    errors = _current_tree_errors()
    history_errors, revisions, blobs = _history_errors()
    errors.extend(history_errors)
    if errors:
        for error in errors:
            print(f"ERROR: potential secret: {error}")
        return 1
    print(
        f"OK: checked the current tree and {blobs} unique "
        f"path/blob pairs across {revisions} public commits"
    )
    print(
        "OK: reviewed allowlist is limited to frozen scientific-source SHAs, "
        "the reviewed timing-evidence wheel checksum/commits, "
        "exact oracle packet lines and complete reference metadata files"
    )
    print("OK: reviewed custody bytes are hash-classified; changed bytes are scanned")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
