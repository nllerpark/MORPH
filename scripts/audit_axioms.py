#!/usr/bin/env python3
"""Repo-wide per-declaration transitive axiom audit for the MORPH Lean metatheory.

Enumerates every top-level ``theorem``/``lemma`` in ``src/lean/*.lean``,
resolves its fully-qualified name (namespace/section aware), generates a Lean
audit file containing one ``#print axioms <name>`` command per declaration,
runs it through ``lake env lean``, and asserts that the transitive axiom
dependencies of every declaration are contained in the classical allowlist:

    {propext, Quot.sound, Classical.choice}

``sorryAx`` is always rejected. Any axiom outside the allowlist is rejected.
``native_decide`` is NOT classified as unauthorized by itself: the audit
inspects the actual transitive axiom dependencies and additionally reports
any ``native_decide`` occurrence informationally.

A source-level scan (comments stripped) rejects ``sorry``, ``admit``, custom
``axiom`` declarations, ``unsafe``, and ``implemented_by`` in code position.

Exit status: 0 = audit passed, 1 = violation or audit failure.

Usage:
    python3 scripts/audit_axioms.py [--markdown OUT.md] [--json OUT.json]
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "src" / "lean"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = ("sorryAx", "sorry", "admit")

# Module roots, matching lakefile.lean `lean_lib Morphed` roots.
MODULES = [
    "Morphed", "SemanticIntegrity", "RepresentationBoundary", "MorphRuntime",
    "MorphMetatheory", "MorphCertValidator", "MorphScheduling", "MorphLambek",
    "MorphDiscourse", "MorphInformation", "MorphRepComplexity",
    "MorphReverseSemantics", "MorphProofDecompilation", "MorphSemanticGeneration",
    "MorphExpositionCompression", "MorphBidirectional", "MorphJustification",
    "MorphArithmetic", "MorphMatrixCert", "MorphDependent",
    "MorphDependentCore", "MorphSerializedDependent", "MorphSerializedWire",
    "MorphScopedLogic", "MorphDependentExtension", "MorphNatWireRoundtrip", "MorphIndependentAudit",
    "MorphExecutableRefinement", "MorphForwardWire", "MorphRawSourceParser",
    "MorphSymbolicRoundtrip", "MorphNatArithmetic", "MorphDAGBounds",
]

NS_OPEN = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)\s*$")
SEC_OPEN = re.compile(r"^section\s+([A-Za-z0-9_.]+)\s*$")
END = re.compile(r"^end\s*([A-Za-z0-9_.]+)?\s*$")
THM = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z0-9_.?']+)\b")
NATIVE_DECIDE = re.compile(r"\bnative_decide\b")
DECL_AXIOM = re.compile(r"^axiom\s+")
UNSAFE = re.compile(r"\bunsafe\b")
IMPL_BY = re.compile(r"\bimplemented_by\b")


def strip_comments(text: str) -> str:
    """Remove block comments (/-- ... -/ and /- ... -/) and line comments (--)."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


@dataclass
class Decl:
    name: str          # fully qualified
    short: str         # declared identifier
    module: str        # source file stem
    line: int


def collect_decls() -> list[Decl]:
    decls: list[Decl] = []
    for path in sorted(LEAN_DIR.glob("*.lean")):
        text = path.read_text(encoding="utf-8")
        stripped = strip_comments(text)
        stack: list[tuple[str, str]] = []  # (kind, name) for namespace/section
        for lineno, line in enumerate(stripped.splitlines(), start=1):
            if m := NS_OPEN.match(line):
                stack.append(("namespace", m.group(1)))
                continue
            if m := SEC_OPEN.match(line):
                stack.append(("section", m.group(1)))
                continue
            if m := END.match(line):
                if not stack:
                    raise RuntimeError(f"{path.name}:{lineno}: 'end' without open block")
                kind, name = stack.pop()
                if m.group(1) and m.group(1) != name:
                    raise RuntimeError(
                        f"{path.name}:{lineno}: 'end {m.group(1)}' does not close '{kind} {name}'"
                    )
                continue
            if m := THM.match(line):
                prefix = ".".join(n for k, n in stack if k == "namespace")
                qual = f"{prefix}.{m.group(1)}" if prefix else m.group(1)
                decls.append(Decl(qual, m.group(1), path.stem, lineno))
    return decls


def scan_sources(decls: list[Decl]) -> dict:
    findings = {"sorry_or_admit": [], "custom_axiom_decl": [], "unsafe": [],
                "implemented_by": [], "native_decide": []}
    for path in sorted(LEAN_DIR.glob("*.lean")):
        stripped = strip_comments(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(stripped.splitlines(), start=1):
            for tok in FORBIDDEN_TOKENS:
                if re.search(rf"\b{re.escape(tok)}\b", line):
                    findings["sorry_or_admit"].append(f"{path.name}:{lineno}: {tok}")
            if DECL_AXIOM.match(line):
                findings["custom_axiom_decl"].append(f"{path.name}:{lineno}")
            if UNSAFE.search(line):
                findings["unsafe"].append(f"{path.name}:{lineno}")
            if IMPL_BY.search(line):
                findings["implemented_by"].append(f"{path.name}:{lineno}")
            if NATIVE_DECIDE.search(line):
                findings["native_decide"].append(f"{path.name}:{lineno}")
    return findings


AX_DEP = re.compile(
    r"^'(?P<name>[^']+)' depends on axioms:\s*\[(?P<axioms>[^\]]*)\]",
    re.MULTILINE | re.DOTALL,
)
AX_NONE = re.compile(
    r"^'(?P<name>[^']+)' does not depend on any axioms", re.MULTILINE
)


def run_audit(decls: list[Decl]) -> tuple[dict, str, int]:
    lines = [f"import {m}" for m in MODULES]
    lines.append("")
    for d in decls:
        lines.append(f"#print axioms {d.name}")
    audit_src = "\n".join(lines) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(audit_src)
        audit_path = fh.name
    proc = subprocess.run(
        ["lake", "env", "lean", audit_path],
        cwd=REPO_ROOT, capture_output=True, text=True, timeout=600,
    )
    output = proc.stdout + proc.stderr
    results: dict[str, set] = {}
    errors: list[str] = []
    for m in AX_DEP.finditer(output):
        axioms = {a.strip() for a in m.group("axioms").split(",") if a.strip()}
        results[m.group("name")] = axioms
    for m in AX_NONE.finditer(output):
        results[m.group("name")] = set()
    unparsed = AX_NONE.sub("", AX_DEP.sub("", output))
    for raw in unparsed.splitlines():
        line = raw.strip()
        if line and not line.startswith("Morphed") and "import" not in line[:12]:
            errors.append(line)
    missing = [d.name for d in decls if d.name not in results]
    return results, output, proc.returncode, missing, errors  # type: ignore[return-value]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--markdown", metavar="OUT", help="write per-declaration Markdown table")
    ap.add_argument("--json", metavar="OUT", help="write machine-readable JSON report")
    args = ap.parse_args()

    decls = collect_decls()
    print(f"Collected {len(decls)} top-level theorem/lemma declarations "
          f"across {len(set(d.module for d in decls))} modules.")

    findings = scan_sources(decls)
    violations: list[str] = []
    for key in ("sorry_or_admit", "custom_axiom_decl", "unsafe", "implemented_by"):
        for item in findings[key]:
            violations.append(f"FORBIDDEN ({key}): {item}")
    if findings["native_decide"]:
        print("NOTE native_decide occurrences (inspect actual dependencies; not "
              "automatically unauthorized):")
        for item in findings["native_decide"]:
            print(f"  {item}")

    results, output, rc, missing, errors = run_audit(decls)  # type: ignore[misc]
    if rc != 0:
        print("ERROR: audit Lean file failed to elaborate:\n" + output[-4000:])
        return 1
    if errors:
        print("ERROR: unexpected diagnostics from audit file:")
        for e in errors[:20]:
            print("  " + e)
        return 1
    if missing:
        print(f"ERROR: {len(missing)} declarations produced no #print axioms result:")
        for m in missing[:20]:
            print("  " + m)
        return 1

    profiles: dict[str, list[str]] = {}
    for d in decls:
        axioms = results[d.name]
        bad = axioms - ALLOWED_AXIOMS
        if "sorryAx" in axioms:
            violations.append(f"SORRYAX: {d.name}")
        if bad:
            violations.append(f"UNAUTHORIZED AXIOMS in {d.name}: {sorted(bad)}")
        key = ", ".join(sorted(axioms)) if axioms else "(none)"
        profiles.setdefault(key, []).append(d.name)

    print("\nAxiom profiles (transitive, per declaration):")
    for key in sorted(profiles, key=lambda k: (-len(profiles[k]), k)):
        print(f"  [{key}]  x{len(profiles[key])}")

    if violations:
        print(f"\nAUDIT FAILED with {len(violations)} violation(s):")
        for v in violations[:40]:
            print("  " + v)
        return 1

    print(f"\nAUDIT PASSED: {len(decls)}/{len(decls)} declarations; transitive axiom "
          f"dependencies ⊆ {{propext, Quot.sound, Classical.choice}}; no sorryAx; "
          f"no forbidden constructs.")

    if args.markdown:
        md = ["# Repo-Wide Per-Declaration Axiom Audit", "",
              f"Generated by `scripts/audit_axioms.py` against Lean "
              f"`{subprocess.run(['lean', '--version'], capture_output=True, text=True).stdout.splitlines()[0]}`.",
              "",
              f"- Declarations audited: {len(decls)}",
              "- Allowed transitive axioms: `propext`, `Quot.sound`, `Classical.choice`",
              "- `sorryAx`: rejected; forbidden-construct scan: passed",
              "",
              "| Declaration | Module | Transitive axioms |",
              "|---|---|---|"]
        for d in sorted(decls, key=lambda d: (d.module, d.name)):
            ax = ", ".join(sorted(results[d.name])) or "none"
            md.append(f"| `{d.name}` | {d.module}.lean | {ax} |")
        Path(args.markdown).write_text("\n".join(md) + "\n", encoding="utf-8")
        print(f"Wrote Markdown table: {args.markdown}")

    if args.json:
        report = {
            "declarations_audited": len(decls),
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "profiles": {k: sorted(v) for k, v in profiles.items()},
            "per_declaration": {d.name: sorted(results[d.name]) for d in decls},
            "findings": findings,
            "audit": "PASSED" if not violations else "FAILED",
        }
        Path(args.json).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote JSON report: {args.json}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
