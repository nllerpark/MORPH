"""Model-independent JSON protocol for local LLM integration.

Enables any ordinary local LLM that understands Python, TeX, and mathematics
(without Lean training or cloud inference) to submit proofs, inspect structured
obligations and source-mapped diagnostics, and perform targeted local repairs
on individual failing IR nodes.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .diagnostics import Diagnostic, DiagnosticSeverity
from .pipeline import CompilationResult, MorphCompiler

PROTOCOL_VERSION = "morph-protocol/1.0"


@dataclass
class SubmissionRequest:
    proof_source: str
    proof_frontend: str = "python"
    proof_filename: str = "<llm_proof>"
    statement_source: str | None = None
    statement_frontend: str = "tex"
    statement_filename: str = "<statement>"
    verify: bool = True
    profile: str = "lean-core"

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> SubmissionRequest:
        return cls(
            proof_source=str(data["proof_source"]),
            proof_frontend=str(data.get("proof_frontend", "python")),
            proof_filename=str(data.get("proof_filename", "<llm_proof>")),
            statement_source=data.get("statement_source"),
            statement_frontend=str(data.get("statement_frontend", "tex")),
            statement_filename=str(data.get("statement_filename", "<statement>")),
            verify=bool(data.get("verify", True)),
            profile=str(data.get("profile", "lean-core")),
        )


@dataclass
class LocalRepairRequest:
    """Targeted repair request scoped to a single failing IR node / source span."""

    ir_node_id: str | None
    error_code: str
    mathematical_problem: str
    source_span: dict[str, Any] | None
    suggested_action: str
    requires_full_regeneration: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "ir_node_id": self.ir_node_id,
            "error_code": self.error_code,
            "mathematical_problem": self.mathematical_problem,
            "source_span": self.source_span,
            "suggested_action": self.suggested_action,
            "requires_full_regeneration": self.requires_full_regeneration,
        }


def build_local_repair_requests(result: CompilationResult) -> list[LocalRepairRequest]:
    """Generate targeted, non-Lean repair requests for a local LLM."""
    requests: list[LocalRepairRequest] = []
    for diag in result.diagnostics:
        if diag.severity not in {DiagnosticSeverity.ERROR, DiagnosticSeverity.OBLIGATION}:
            continue
        requests.append(
            LocalRepairRequest(
                ir_node_id=diag.ir_node_id,
                error_code=diag.code,
                mathematical_problem=diag.message,
                source_span=diag.span.to_dict() if diag.span else None,
                suggested_action=diag.repair_hint
                or "Provide a valid mathematical justification or missing assumption for this step.",
                requires_full_regeneration=diag.ir_node_id is None,
            )
        )
    return requests


def format_human_explanation(diagnostics_payload: dict[str, Any]) -> str:
    """Render structured diagnostics JSON into clear mathematical prose for humans or LLMs."""
    lines: list[str] = []
    status = diagnostics_payload.get("status", "UNKNOWN")
    thm = diagnostics_payload.get("theorem_name", "unknown")
    lines.append(f"Theorem `{thm}` — Status: {status}")

    obligations = diagnostics_payload.get("obligations", [])
    if obligations:
        lines.append("\nUnresolved proof obligations:")
        for ob in obligations:
            lines.append(f"  - [{ob.get('id')}] {ob.get('prop')}  ({ob.get('reason')})")

    diags = diagnostics_payload.get("diagnostics", [])
    if not diags:
        lines.append("\nNo errors or warnings reported.")
    else:
        lines.append("\nDiagnostics:")
        for d in diags:
            sev = str(d.get("severity", "info")).upper()
            code = d.get("code", "DIAG")
            msg = d.get("message", "")
            span = d.get("span")
            loc = ""
            if isinstance(span, dict):
                loc = f" at {span.get('file', '<src>')}:{span.get('line', 1)}:{span.get('col', 1)}"
            node = f" [IR node: {d['ir_node_id']}]" if d.get("ir_node_id") else ""
            lines.append(f"  [{sev}] {code}{loc}{node}: {msg}")
            if d.get("repair_hint"):
                lines.append(f"    Hint: {d['repair_hint']}")

    repair_reqs = diagnostics_payload.get("local_repair_requests", [])
    if repair_reqs:
        lines.append("\nTargeted local repair targets (no full proof regeneration needed):")
        for r in repair_reqs:
            target = r.get("ir_node_id") or "theorem-level"
            lines.append(f"  - Target `{target}` ({r.get('error_code')}): {r.get('suggested_action')}")

    return "\n".join(lines)


def process_submission(
    payload: dict[str, Any],
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Handle a complete local-LLM submission JSON request and return a structured response."""
    req = SubmissionRequest.from_dict(payload)
    compiler = MorphCompiler(repo_root=repo_root, profile=req.profile)
    result = compiler.compile_and_verify(
        proof_source=req.proof_source,
        proof_frontend=req.proof_frontend,
        proof_filename=req.proof_filename,
        statement_source=req.statement_source,
        statement_frontend=req.statement_frontend,
        statement_filename=req.statement_filename,
        verify=req.verify,
    )
    repairs = build_local_repair_requests(result)
    resp = result.to_dict()
    resp["protocol_version"] = PROTOCOL_VERSION
    resp["local_repair_requests"] = [r.to_dict() for r in repairs]
    return resp
