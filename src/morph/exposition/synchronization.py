"""Formal Proof <-> Mathematical Document Synchronization & Stale-Exposition Detection.

Embeds and reads traceable verification manifests (`% MORPH_SYNC_MANIFEST: {...}` in TeX
or `<!-- MORPH_SYNC_MANIFEST: {...} -->` in Markdown), detects stale expositions after
Lean modifications, and classifies mathematical changes cleanly:
- `UNCHANGED`
- `STYLISTIC_ONLY` (proof text/body changed while elaborated statement & deps identical)
- `SEMANTICALLY_EQUIVALENT` (alpha-invariant De Bruijn statement hash identical)
- `MATHEMATICAL_STRENGTHENING` (fewer hypotheses for identical conclusion)
- `MATHEMATICAL_WEAKENING` (more hypotheses for identical conclusion)
- `INCOMPATIBLE_CHANGE` (binders or conclusion changed)
- `UNKNOWN` (cannot decide equivalence)

Never silently overwrites an exposition when the underlying theorem has changed.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


@dataclass
class SyncChangeReport:
    """Structured synchronization report comparing a generated exposition against current Lean truth."""

    declaration: str
    stale: bool
    classification: str  # UNCHANGED | STYLISTIC_ONLY | SEMANTICALLY_EQUIVALENT | MATHEMATICAL_STRENGTHENING | MATHEMATICAL_WEAKENING | INCOMPATIBLE_CHANGE | UNKNOWN
    details: list[str] = field(default_factory=list)
    recorded_manifest: dict[str, Any] = field(default_factory=dict)
    current_manifest: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "declaration": self.declaration,
            "stale": self.stale,
            "classification": self.classification,
            "details": list(self.details),
            "recorded_manifest": dict(self.recorded_manifest),
            "current_manifest": dict(self.current_manifest),
        }


def build_sync_manifest(
    *,
    declaration: str,
    profile: str,
    toolchain: str,
    statement_digest: str,
    debruijn_hash: str,
    proof_digest: str,
    dependency_digest: str,
    axioms: list[str],
    assumptions: list[str],
    conclusion_str: str,
    status: str,
    source_file: str | None = None,
    module_imports: list[str] | None = None,
) -> dict[str, Any]:
    return {
        "morph_version": "0.5.0-round5",
        "declaration": declaration,
        "profile": profile,
        "toolchain": toolchain,
        "source_file": source_file,
        "module_imports": list(module_imports or []),
        "statement_digest": statement_digest,
        "debruijn_hash": debruijn_hash,
        "proof_digest": proof_digest,
        "dependency_digest": dependency_digest,
        "axioms": list(axioms),
        "assumptions": list(assumptions),
        "conclusion_str": conclusion_str,
        "certification_status": status,
    }


def extract_manifest_from_document(doc_text: str) -> dict[str, Any] | None:
    """Extract embedded `% MORPH_SYNC_MANIFEST:` (TeX) or `<!-- MORPH_SYNC_MANIFEST: ... -->` (Markdown)."""
    m_tex = re.search(r"^%\s*MORPH_SYNC_MANIFEST:\s*(\{.*\})\s*$", doc_text, flags=re.MULTILINE)
    if m_tex:
        try:
            return json.loads(m_tex.group(1))
        except json.JSONDecodeError:
            return None
    m_md = re.search(r"<!--\s*MORPH_SYNC_MANIFEST:\s*(\{.*?\})\s*-->", doc_text)
    if m_md:
        try:
            return json.loads(m_md.group(1))
        except json.JSONDecodeError:
            return None
    return None


def compare_manifests(recorded: dict[str, Any], current: dict[str, Any]) -> SyncChangeReport:
    """Compare recorded exposition manifest against freshly extracted Lean declaration manifest."""
    decl = str(recorded.get("declaration", current.get("declaration", "unknown")))
    details: list[str] = []

    rec_stmt = recorded.get("statement_digest", "")
    cur_stmt = current.get("statement_digest", "")
    rec_db = recorded.get("debruijn_hash", "")
    cur_db = current.get("debruijn_hash", "")
    rec_pf = recorded.get("proof_digest", "")
    cur_pf = current.get("proof_digest", "")
    rec_dep = recorded.get("dependency_digest", "")
    cur_dep = current.get("dependency_digest", "")

    if rec_stmt == cur_stmt and rec_pf == cur_pf and rec_dep == cur_dep:
        return SyncChangeReport(
            declaration=decl,
            stale=False,
            classification="UNCHANGED",
            details=["Statement, proof term, and dependencies match verbatim."],
            recorded_manifest=recorded,
            current_manifest=current,
        )

    if rec_stmt == cur_stmt:
        if rec_pf != cur_pf:
            details.append("Proof body digest changed while elaborated theorem statement remained identical.")
        if rec_dep != cur_dep:
            details.append("Proof dependency or axiom digest changed while theorem statement remained identical.")
        return SyncChangeReport(
            declaration=decl,
            stale=True,
            classification="STYLISTIC_ONLY" if rec_dep == cur_dep else "SEMANTICALLY_EQUIVALENT",
            details=details,
            recorded_manifest=recorded,
            current_manifest=current,
        )

    if rec_db and cur_db and rec_db == cur_db:
        return SyncChangeReport(
            declaration=decl,
            stale=True,
            classification="SEMANTICALLY_EQUIVALENT",
            details=["Elaborated Lean syntax changed (e.g., alpha-renaming or comparison orientation), but alpha-invariant De Bruijn semantic statement is identical."],
            recorded_manifest=recorded,
            current_manifest=current,
        )

    # Compare assumptions vs conclusion for honest strengthening/weakening detection
    rec_as = set(recorded.get("assumptions", []))
    cur_as = set(current.get("assumptions", []))
    rec_concl = recorded.get("conclusion_str", "")
    cur_concl = current.get("conclusion_str", "")

    if rec_concl and rec_concl == cur_concl:
        if cur_as < rec_as:
            return SyncChangeReport(
                declaration=decl,
                stale=True,
                classification="MATHEMATICAL_STRENGTHENING",
                details=[f"Conclusion unchanged (`{cur_concl}`), but hypothesis set shrank: removed {sorted(rec_as - cur_as)}."],
                recorded_manifest=recorded,
                current_manifest=current,
            )
        if rec_as < cur_as:
            return SyncChangeReport(
                declaration=decl,
                stale=True,
                classification="MATHEMATICAL_WEAKENING",
                details=[f"Conclusion unchanged (`{cur_concl}`), but additional hypothesis(es) added: {sorted(cur_as - rec_as)}."],
                recorded_manifest=recorded,
                current_manifest=current,
            )

    if rec_concl != cur_concl:
        return SyncChangeReport(
            declaration=decl,
            stale=True,
            classification="INCOMPATIBLE_CHANGE",
            details=[f"Theorem conclusion changed from `{rec_concl}` to `{cur_concl}`."],
            recorded_manifest=recorded,
            current_manifest=current,
        )

    return SyncChangeReport(
        declaration=decl,
        stale=True,
        classification="UNKNOWN",
        details=["Statement digest differs and semantic equivalence is not decidably established."],
        recorded_manifest=recorded,
        current_manifest=current,
    )


def audit_exposition_file(path: Path) -> dict[str, Any]:
    """Audit a generated TeX/Markdown exposition file for provenance manifest & completeness."""
    text = path.read_text(encoding="utf-8")
    manifest = extract_manifest_from_document(text)
    issues: list[str] = []
    if manifest is None:
        issues.append("MISSING_SYNC_MANIFEST: No embedded MORPH_SYNC_MANIFEST found.")
    else:
        if "sorryAx" in manifest.get("axioms", []):
            issues.append("FORBIDDEN_AXIOM: Manifest records sorryAx.")
        if not manifest.get("statement_digest"):
            issues.append("MISSING_STATEMENT_DIGEST")
    body_no_manifest = re.sub(r"^%\s*MORPH_SYNC_MANIFEST:.*$", "", text, flags=re.MULTILINE)
    if re.search(r"\bsorry\b", body_no_manifest, flags=re.IGNORECASE):
        issues.append("UNEXPECTED_SORRY_TEXT")
    return {
        "file": str(path),
        "valid_manifest": manifest is not None and len(issues) == 0,
        "manifest": manifest,
        "issues": issues,
    }
