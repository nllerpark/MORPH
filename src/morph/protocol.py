"""Model-independent JSON protocol for local LLM integration.

Enables any ordinary local LLM that understands Python, TeX, and mathematics
(without Lean training or cloud inference) to submit proofs, inspect structured
obligations and source-mapped diagnostics, and perform targeted local repairs
on individual failing IR nodes.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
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


_FORBIDDEN_FEEDBACK_TOKENS = (
    "Mathlib", "linarith", "nlinarith", "ring_nf", "field_simp", "omega", "grind",
    ":= by", "#print axioms", "MorphRuntime", "MorphGenerated", "MorphIndependent",
)

_TEX_MACRO_REPLACEMENTS = {
    "\\land": "conjunction with `and`, e.g. `(U and V)`",
    "\\lor": "disjunction with `or`, e.g. `(U or V)`",
    "\\lnot": "negation with `not`, e.g. `not U`",
    "\\to": "implication with `implies(U, V)`",
    "\\implies": "implication with `implies(U, V)`",
    "\\Rightarrow": "implication with `implies(U, V)`",
    "\\rightarrow": "implication with `implies(U, V)`",
}
_TEX_MACRO_PATTERNS = {
    "UNSUPPORTED_TEX_MACRO": re.compile(r"Unsupported TeX macro `(\\[A-Za-z]+)` in a proof line\."),
    "UNSUPPORTED_PROPOSITION_FORM": re.compile(r"Implication macro `(\\[A-Za-z]+)` is not supported inside proof-line propositions\."),
}


def _extract_public_input_goals(proof_source: str, frontend: str = "tex") -> tuple[str | None, str | None]:
    """Extract expected & observed mathematical goals strictly from the user's own public input."""
    if not proof_source:
        return None, None
    if frontend == "tex":
        m_thm = re.search(r"\\begin\{theorem\}(?:\[[^\]]*\])?\s*(.*?)\\end\{theorem\}", proof_source, re.S)
        expected_goal = " ".join(m_thm.group(1).strip().split()) if m_thm else None
        m_prf = re.search(r"\\begin\{proof\}\s*(.*?)\\end\{proof\}", proof_source, re.S)
        observed_last = None
        if m_prf:
            lines = [ln.strip() for ln in m_prf.group(1).splitlines() if ln.strip() and ln.strip().rstrip(".") != "QED"]
            if lines:
                observed_last = lines[-1]
        return expected_goal, observed_last
    if frontend == "discourse":
        m_goal = re.search(r"^(?:Goal|Prove)\s*:\s*(.+)$", proof_source, re.M)
        expected_goal = m_goal.group(1).strip() if m_goal else None
        step_lines = [
            ln.strip()
            for ln in proof_source.splitlines()
            if ln.strip() and re.match(r"^(?:Have|Since|Therefore|By theorem)\b", ln.strip())
        ]
        return expected_goal, (step_lines[-1] if step_lines else None)
    return None, None


def _sanitize_source_message(code: str, message: str) -> str:
    """Render a safe, source-level mathematical explanation with zero Lean or oracle leakage."""
    if code == "LEAN_VERIFICATION_ERROR":
        return "This proof step could not be verified from the available premises; add the missing intermediate mathematical step(s)."
    clean = " ".join((message or "").split())
    for tok in _FORBIDDEN_FEEDBACK_TOKENS:
        if tok in clean:
            return "Verification failed on this step; check the mathematical justification and syntax."
    return clean[:200]


_NON_ACTIONABLE_DIAG_CODES = frozenset(
    {
        "LEAN_VERIFICATION_WARNING",
    }
)


def _is_actionable_diagnostic(diag: dict[str, Any], has_verification_error: bool) -> bool:
    """Filter non-actionable linter warnings and secondary sorryAx artifacts."""
    sev = str(diag.get("severity", "")).lower()
    if sev in {"warning", "info"}:
        return False
    code = str(diag.get("code", ""))
    if code in _NON_ACTIONABLE_DIAG_CODES or code.endswith("_WARNING"):
        return False
    if has_verification_error and code == "FORBIDDEN_AXIOM":
        return False
    return True


def format_source_repair_feedback(
    diagnostics_payload: dict[str, Any],
    proof_source: str = "",
    *,
    frontend: str = "tex",
    packaging: str = "ok",
    max_diagnostics: int = 3,
) -> str:
    """Build general source-level repair feedback with spans, sanitized causes, and public input goals.

    Never consumes hidden oracle targets or raw Lean verification stderr, never invents spans
    or goals, filters non-actionable linter warnings, and retains actionable grammar guidance.
    """
    status = str(diagnostics_payload.get("status", "OPEN"))
    if not re.fullmatch(r"[A-Za-z0-9_]+", status):
        status = "OPEN"
    fence = {"tex": "tex", "discourse": "morph", "python": "python"}.get(frontend, frontend)
    src_lines = proof_source.splitlines() if proof_source else []

    raw_diags = diagnostics_payload.get("diagnostics", [])
    has_ver_err = any(str(d.get("code", "")) == "LEAN_VERIFICATION_ERROR" for d in raw_diags)
    actionable = [d for d in raw_diags if _is_actionable_diagnostic(d, has_ver_err)]
    codes = [str(d.get("code", "ERROR")) for d in actionable]
    words = " ".join(str(d.get("message", "")) for d in actionable).lower()

    out: list[str] = [
        f"Your MORPH {frontend} proof did not verify. Fix the reported source issue(s) and return ONLY one ```{fence} ... ``` code block:",
        "",
        f"Stage: {status}.",
    ]

    if packaging in ("malformed_fence", "ambiguous_fences", "wrong_language") or not proof_source.strip():
        out.append(f"Packaging issue: `{packaging}` (output exactly one complete ```{fence} ... ``` block).")

    if actionable:
        out.append("Source diagnostics:")
        seen: set[str] = set()
        for d in actionable[:max_diagnostics]:
            code = str(d.get("code", "ERROR"))
            span = d.get("span") if isinstance(d.get("span"), dict) else None
            ln_no = span.get("line") if span else None
            col_no = span.get("col") if span else None
            snippet = ""
            if isinstance(ln_no, int) and 1 <= ln_no <= len(src_lines):
                snippet = src_lines[ln_no - 1].strip()
            elif span and span.get("snippet"):
                snippet = str(span["snippet"]).strip()
            # Never invent spans: include line/col only when an actual source span exists
            if isinstance(ln_no, int) and ln_no > 0:
                loc = f" at line {ln_no}:{col_no}" if (isinstance(col_no, int) and col_no > 0) else f" at line {ln_no}"
            else:
                loc = ""
            msg = _sanitize_source_message(code, str(d.get("message", "")))
            entry = f"- [{code}]{loc}" + (f" (`{snippet[:120]}`)" if snippet else "") + f": {msg}"
            if entry not in seen:
                seen.add(entry)
                out.append(entry)

    # Public input-derived expected vs. observed mathematical goals (never private oracle, never invented!)
    expected_goal, observed_last = _extract_public_input_goals(proof_source, frontend)
    if expected_goal:
        out.append(f"Input theorem statement: `{expected_goal[:160]}`")
    if observed_last:
        out.append(f"Last proof step observed: `{observed_last[:160]}`")

    # Targeted general grammar/scope guidance (retained for verification errors too, no case-specific hints)
    guidance: list[str] = []
    if frontend == "tex":
        for d in actionable:
            pat = _TEX_MACRO_PATTERNS.get(str(d.get("code", "")))
            m = pat.fullmatch(str(d.get("message", ""))) if pat else None
            macro = m.group(1) if m else None
            if macro in _TEX_MACRO_REPLACEMENTS:
                tip = f"Replace `{macro}` in proof lines with {_TEX_MACRO_REPLACEMENTS[macro]} (keep the theorem statement unchanged)."
                if tip not in guidance:
                    guidance.append(tip)

    grammar_issue = (
        has_ver_err
        or any("SYNTAX" in c or "UNSUPPORTED" in c or "PARSE" in c or "UNRECOGNIZED" in c for c in codes)
        or "unrecognized" in words
        or packaging in ("malformed_fence", "ambiguous_fences", "wrong_language")
    )
    if grammar_issue and frontend in ("tex", "discourse"):
        guidance.append(
            "Use controlled proof lines only: `Have step: <prop>.`, `Since h1, h2, <prop>.` (or named `Since h1, h2, step: <prop>.`), and `QED.` "
            "Write explicit multiplication (`2*a*b`) and do not write prose phrases like `we have`."
        )
    if any("DEPENDENCY" in c or "HYPOTHESIS" in c or "SCOPE" in c for c in codes) or "dependency" in words or "scope" in words:
        guidance.append(
            "Cite only premises already in scope; implication hypotheses from the theorem statement are named `h_1`, `h_2`, ... in order."
        )
    if any("GOAL_MISMATCH" in c or "STATEMENT" in c or "MISSING_CONCLUSION" in c for c in codes):
        guidance.append(
            "Keep statement declarations in the theorem environment and make the final proof step establish the theorem's conclusion."
        )

    if guidance:
        out.append("Guidance:")
        for g in guidance:
            out.append(f"- {g}")

    return "\n".join(out)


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
