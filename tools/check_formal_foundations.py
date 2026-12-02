"""Check F0 source custody, contract references and the fresh Lean axiom report."""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_boschloo_reference import (  # noqa: E402
    FNCH_PROOF_FILES,
    FOUNDATION_ONLY_FILES,
    FOUNDATIONS_MANIFEST,
    PRODUCTION_CORRESPONDENCE,
    PRODUCTION_PROOF_FILES,
    lean_code,
    lean_imports,
)

ENTRY = "ExactCIs.AxiomAudit"
AUDIT_FILE = "ExactCIs/AxiomAudit.lean"
FNCH_AUDIT_FILE = "ExactCIs/FNCH/ModeMomentsAudit.lean"
AXIOM_COMMAND = re.compile(r"^#print axioms ([\w.]+)$", re.M)
UNPROVED_DECLARATION = re.compile(r"\b(?:sorry|admit|axiom)\b")
SHARED_FILES = {
    "ExactCIs/Table.lean",
    "ExactCIs/FiniteProbability.lean",
    "ExactCIs/FNCH/Support.lean",
    "ExactCIs/FNCH/Recurrence.lean",
    "ExactCIs/Numerics/BracketCertificate.lean",
}
SOURCE_FILES = (FOUNDATION_ONLY_FILES - {FOUNDATIONS_MANIFEST}) | SHARED_FILES
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT_LINE = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
)


def read_json(path: Path) -> dict:
    return json.loads(path.read_bytes())


def _sha256(data: bytes) -> str:
    return "-".join(re.findall(".{8}", hashlib.sha256(data).hexdigest()))


def _python_symbols(body: list[ast.stmt], prefix: str = "") -> set[str]:
    symbols: set[str] = set()
    for node in body:
        if isinstance(node, ast.ClassDef):
            name = prefix + node.name
            symbols.add(name)
            symbols.update(_python_symbols(node.body, name + "."))
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            symbols.add(prefix + node.name)
        elif isinstance(node, ast.Assign):
            symbols.update(
                prefix + target.id
                for target in node.targets
                if isinstance(target, ast.Name)
            )
    return symbols


def _check_contracts(root: Path, audit_names: set[str]) -> list[str]:
    contracts = read_json(root / "formal/contracts.json")
    correspondence = read_json(root / "formal/correspondence.json")
    rows = {row["contract_id"]: row for row in contracts["contracts"]}
    maps = {row["contract_id"]: row for row in correspondence["mappings"]}
    proved = {key for key, row in rows.items() if row["status"] == "PROVED"}
    if (
        contracts["schema"] != "exactcis.formal.contract_inventory.v1"
        or correspondence["schema"] != "exactcis.formal.correspondence.v1"
        or len(rows) != len(contracts["contracts"])
        or len(maps) != len(correspondence["mappings"])
        or set(maps) != proved
    ):
        return ["invalid or incomplete F0 contract and correspondence inventory"]

    errors = []
    u0 = contracts["u0_source"]
    spec_path = "docs_md/unconditional_exact_specification.md"
    spec = (root / spec_path).read_bytes()
    u0_ids = set(re.findall(rb"^\| `(U-[A-Z0-9-]+)` \|", spec, re.M))
    if (
        u0["path"] != spec_path
        or _sha256(spec) != u0["sha256"]
        or {key.encode() for key in rows if key.startswith("U-")} != u0_ids
    ):
        errors.append("merged U0 specification or formalisation target IDs differ")

    symbols_by_path: dict[str, set[str]] = {}
    for key, row in rows.items():
        if row["status"] not in contracts["status_values"]:
            errors.append(f"unknown status for {key}")
        for locus in row["python_source_locus"]:
            path, _, names = locus.partition(":")
            if path == spec_path:
                continue
            source = Path(path)
            if (
                not path.startswith("src/exactcis/")
                or source.suffix != ".py"
                or ".." in source.parts
                or not (root / source).is_file()
            ):
                errors.append(f"{key} has an unresolved source path: {path}")
                continue
            if path not in symbols_by_path:
                symbols_by_path[path] = _python_symbols(
                    ast.parse((root / source).read_bytes()).body
                )
            if set(names.split(",")) - symbols_by_path[path]:
                errors.append(f"{key} has an unresolved Python symbol: {locus}")

    for key, mapping in maps.items():
        row = rows[key]
        theorem_names = row["lean_module_theorem"].split("; ")
        if (
            mapping["lean_theorems"] != theorem_names
            or set(theorem_names) - audit_names
            or mapping["python_source_locus"] != row["python_source_locus"]
        ):
            errors.append(f"F0 correspondence differs from audited contract: {key}")
    return errors


def check_axioms(report: str, expected: set[str]) -> list[str]:
    errors = []
    observed: set[str] = set()
    single_line_entries = re.sub(r",\n +(?=[A-Za-z.]+)", ", ", report)
    for line in single_line_entries.splitlines():
        if not line.strip():
            continue
        match = REPORT_LINE.fullmatch(line)
        if match is None:
            errors.append(f"unexpected Lean audit output: {line}")
            continue
        name, axioms = match.groups()
        if name in observed:
            errors.append(f"duplicate Lean axiom report: {name}")
        observed.add(name)
        if axioms and (foreign := set(axioms.split(", ")) - ALLOWED_AXIOMS):
            errors.append(f"unapproved Lean axioms for {name}: {sorted(foreign)}")
    if observed != expected:
        errors.append(
            "Lean axiom report declaration list differs from the audit source"
        )
    return errors


def check(root: Path = ROOT, axioms: str | None = None) -> list[str]:
    formal = root / "formal"
    manifest = read_json(formal / FOUNDATIONS_MANIFEST)
    files = manifest["files"]
    if (
        manifest["schema"] != "exactcis.formal.foundations.v1"
        or manifest["entry_module"] != ENTRY
        or set(files) != SOURCE_FILES
    ):
        return ["invalid or incomplete F0 source manifest"]

    errors = []
    modules = {path[:-5].replace("/", ".") for path in files if path.endswith(".lean")}
    imports = {}
    for relative, pin in files.items():
        path = formal / relative
        if not path.is_file() or path.is_symlink():
            errors.append(f"missing or linked F0 source: {relative}")
            continue
        data = path.read_bytes()
        if pin != {"bytes": len(data), "sha256": _sha256(data)}:
            errors.append(f"F0 source bytes differ: {relative}")
        if relative.endswith(".lean"):
            source = data.decode()
            if UNPROVED_DECLARATION.search(lean_code(source)):
                errors.append(f"project assumption or placeholder in {relative}")
            module = relative[:-5].replace("/", ".")
            imports[module] = set(lean_imports(source)) - {"Mathlib"}
    if errors:
        return errors

    reached = set()
    pending = [ENTRY]
    while pending:
        module = pending.pop()
        if module not in reached:
            reached.add(module)
            pending.extend(imports.get(module, set()))
    if reached != modules:
        errors.append("F0 module selection differs from the audit import closure")

    audit_text = (formal / AUDIT_FILE).read_text(encoding="utf-8")
    audit_names = set(AXIOM_COMMAND.findall(audit_text))
    if not audit_names:
        errors.append("F0 axiom audit has no declarations")
    errors.extend(_check_contracts(root, audit_names))
    if axioms is not None:
        errors.extend(check_axioms(axioms, audit_names))
    return errors


def check_fnch(root: Path = ROOT, axioms: str | None = None) -> list[str]:
    errors = []
    sources = {}
    for relative in sorted(FNCH_PROOF_FILES):
        path = root / "formal" / relative
        if not path.is_file() or path.is_symlink():
            errors.append(f"missing or linked FNCH proof source: {relative}")
            continue
        source = path.read_text(encoding="utf-8")
        sources[relative] = source
        if UNPROVED_DECLARATION.search(lean_code(source)):
            errors.append(f"project assumption or placeholder in {relative}")
    if errors:
        return errors

    audit = sources[FNCH_AUDIT_FILE]
    expected_imports = {
        path[:-5].replace("/", ".") for path in FNCH_PROOF_FILES - {FNCH_AUDIT_FILE}
    }
    if set(lean_imports(audit)) != expected_imports:
        errors.append("FNCH audit target module selection differs")
    names = AXIOM_COMMAND.findall(audit)
    if len(names) != 15 or len(set(names)) != 15:
        errors.append("FNCH audit must name 15 distinct declarations")
    if axioms is not None:
        errors.extend(check_axioms(axioms, set(names)))
    return errors


def check_production_correspondence(root: Path = ROOT) -> list[str]:
    """Check the candidate source bindings used by the correspondence review."""
    manifest = read_json(root / "formal" / PRODUCTION_CORRESPONDENCE)
    rows = manifest["mappings"]
    sources = manifest["sha256"]
    audit = (root / "formal/ExactCIs/Production/AxiomAudit.lean").read_text()
    audited = set(AXIOM_COMMAND.findall(audit))
    if (
        manifest["schema"] != "exactcis.formal.production_correspondence.v1"
        or {row["id"] for row in rows}
        != {
            "boschloo-fixed-null",
            "boschloo-cell",
            "boschloo-replay",
            "conditional-ordered",
            "score-rr",
            "wald-and-pooled",
        }
        or len(rows) != 6
    ):
        return ["invalid or incomplete production correspondence inventory"]

    errors = []
    paths = {"formal/ExactCIs/Production/AxiomAudit.lean"}
    mapped: set[str] = set()
    symbols_by_path: dict[str, set[str]] = {}
    for row in rows:
        for field, start in (("python", "src/exactcis/"), ("tests", "tests/")):
            if not row[field]:
                errors.append(f"missing {field} correspondence for {row['id']}")
            for locus in row[field]:
                path, _, name = locus.partition(":")
                source = root / path
                if (
                    not path.startswith(start)
                    or source.suffix != ".py"
                    or ".." in Path(path).parts
                    or not source.is_file()
                    or source.is_symlink()
                ):
                    errors.append(f"invalid production source locus: {locus}")
                    continue
                paths.add(path)
                if path not in symbols_by_path:
                    symbols_by_path[path] = _python_symbols(
                        ast.parse(source.read_bytes()).body
                    )
                if name not in symbols_by_path[path]:
                    errors.append(f"unresolved production source symbol: {locus}")
        theorems = set(row["lean"])
        mapped.update(theorems)
        if not theorems or len(theorems) != len(row["lean"]) or theorems - audited:
            errors.append(f"unresolved production audit names for {row['id']}")
        for name in theorems & audited:
            paths.add("formal/" + name.rsplit(".", 1)[0].replace(".", "/") + ".lean")
    if mapped != audited:
        errors.append("production correspondence omits audited declarations")
    if paths != set(sources):
        errors.append("production correspondence pin inventory differs")
    for path in sorted(paths & set(sources)):
        source = root / path
        if (
            not source.is_file()
            or source.is_symlink()
            or hashlib.sha256(source.read_bytes()).hexdigest() != sources[path]
        ):
            errors.append(f"production correspondence source bytes differ: {path}")
    return errors


def check_production(root: Path = ROOT, axioms: str | None = None) -> list[str]:
    audit_path = "ExactCIs/Production/AxiomAudit.lean"
    sources = {
        relative: (root / "formal" / relative).read_text(encoding="utf-8")
        for relative in PRODUCTION_PROOF_FILES
    }
    errors = [
        f"project assumption or placeholder in {relative}"
        for relative, source in sources.items()
        if UNPROVED_DECLARATION.search(lean_code(source))
    ]
    expected_imports = {
        path[:-5].replace("/", ".") for path in sources if path != audit_path
    }
    audit = sources[audit_path]
    if set(lean_imports(audit)) != expected_imports:
        errors.append("production audit target module selection differs")
    names = AXIOM_COMMAND.findall(audit)
    declared = {
        path[:-5].replace("/", ".") + "." + name
        for path, source in sources.items()
        if path != audit_path
        for name in re.findall(r"(?m)^(?:@\[simp\] )?theorem (\w+)", lean_code(source))
    }
    if not names or len(set(names)) != len(names) or set(names) != declared:
        errors.append("production audit must name every component theorem exactly once")
    if axioms is not None:
        errors.extend(check_axioms(axioms, set(names)))
    return errors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--axioms", type=Path, help="fresh lake env lean audit transcript"
    )
    parser.add_argument("--fnch-axioms", type=Path, help="fresh FNCH axiom transcript")
    parser.add_argument("--production-axioms", type=Path)
    args = parser.parse_args()
    transcript = args.axioms.read_text(encoding="utf-8") if args.axioms else None
    fnch_report = (
        args.fnch_axioms.read_text(encoding="utf-8") if args.fnch_axioms else None
    )
    production_report = (
        args.production_axioms.read_text(encoding="utf-8")
        if args.production_axioms
        else None
    )
    if errors := (
        check(axioms=transcript)
        + check_fnch(axioms=fnch_report)
        + check_production(axioms=production_report)
        + check_production_correspondence()
    ):
        sys.exit("\n".join(errors))
    print(
        "F0, FNCH, production component and correspondence source checks passed"
        + (" with Lean axiom audit" if transcript is not None else "")
    )
