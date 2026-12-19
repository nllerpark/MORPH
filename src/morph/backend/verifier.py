"""Lean 4 compiler invocation, source-mapped diagnostic translator, and axiom auditor."""

from __future__ import annotations

import re
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from ..diagnostics import (
    ALLOWED_LEAN_AXIOMS,
    FORBIDDEN_LEAN_AXIOMS,
    AxiomAudit,
    Diagnostic,
    DiagnosticSeverity,
    SourceMap,
)

FORBIDDEN_SOURCE_PATTERNS = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "axiom"),
)

LEAN_DIAG_RE = re.compile(
    r"^(?P<file>[^:\n]+):(?P<line>\d+):(?P<col>\d+):\s*(?P<sev>error|warning|info)(?:\([^)]*\))?:\s*(?P<msg>.*)$"
)

AXIOM_LINE_RE = re.compile(
    r"^'(?P<name>[^']+)' depends on axioms: \[(?P<axioms>[^\]]*)\]"
)
NO_AXIOM_LINE_RE = re.compile(
    r"^'(?P<name>[^']+)' does not depend on any axioms"
)


@dataclass
class VerificationResult:
    succeeded: bool
    exit_code: int
    stdout: str
    stderr: str
    diagnostics: list[Diagnostic] = field(default_factory=list)
    axiom_audit: AxiomAudit | None = None
    lean_file: str | None = None
    elaborated_type: str | None = None
    target_elaborated: bool = False


def extract_elaborated_type(compiler_output: str, theorem_name: str) -> str | None:
    """Extract the Lean-elaborated theorem signature printed by `#check @<theorem_name>`."""
    lines = compiler_output.splitlines()
    for i, line in enumerate(lines):
        stripped = line.strip()
        if f"@{theorem_name}" in stripped or (
            stripped.startswith(f"MorphGenerated.{theorem_name}") or stripped.startswith(f"{theorem_name} ")
        ):
            if " : " in stripped:
                # Accumulate any indented continuation lines belonging to the #check output
                parts = [stripped.split(" : ", 1)[1]]
                j = i + 1
                while j < len(lines) and (lines[j].startswith("  ") or lines[j].startswith("\t")):
                    parts.append(lines[j].strip())
                    j += 1
                return " ".join(parts).strip()
    return None


def audit_lean_source_and_output(
    lean_code: str,
    theorem_name: str,
    compiler_output: str,
) -> AxiomAudit:
    """Enforce MORPH strict soundness policy: zero sorry/admit/custom axioms."""
    forbidden_tokens: list[str] = []
    for pat, label in FORBIDDEN_SOURCE_PATTERNS:
        if pat.search(lean_code):
            forbidden_tokens.append(label)

    axioms: list[str] = []
    found_axiom_report = False
    for line in compiler_output.splitlines():
        m = AXIOM_LINE_RE.match(line.strip())
        if m and m.group("name").endswith(theorem_name):
            found_axiom_report = True
            raw = m.group("axioms").strip()
            if raw:
                axioms = [a.strip() for a in raw.split(",") if a.strip()]
        elif NO_AXIOM_LINE_RE.match(line.strip()):
            m2 = NO_AXIOM_LINE_RE.match(line.strip())
            if m2 and m2.group("name").endswith(theorem_name):
                found_axiom_report = True
                axioms = []

    forbidden_axioms = [
        ax
        for ax in axioms
        if ax in FORBIDDEN_LEAN_AXIOMS or ax not in ALLOWED_LEAN_AXIOMS
    ]
    clean = found_axiom_report and not forbidden_tokens and not forbidden_axioms
    return AxiomAudit(
        theorem_name=theorem_name,
        axioms=axioms,
        forbidden_axioms=forbidden_axioms,
        forbidden_tokens=forbidden_tokens,
        clean=clean,
    )


def translate_lean_error(
    raw_message: str,
    role: str,
    description: str,
) -> tuple[str, str, str | None]:
    """Translate raw Lean compiler errors into source-level mathematical diagnostics."""
    lower = raw_message.lower()

    if "type mismatch" in lower:
        return (
            "TYPE_MISMATCH",
            f"Type mismatch at `{description or role}`: generated expression or proof term does not match the expected mathematical type.",
            "Check variable types (Nat vs Int vs Rat vs Real) and ensure explicit coercions or matching domain annotations.",
        )

    if "unknown identifier" in lower or "unknown constant" in lower:
        return (
            "UNRESOLVED_IDENTIFIER",
            f"Unresolved mathematical symbol or theorem at `{description or role}`.",
            "Ensure all variables are bound in scope and all theorem names exist in MORPH's verified theorem registry.",
        )

    if "`omega` could not prove" in lower or "omega" in lower and "failed" in lower:
        return (
            "UNRESOLVED_INFERENCE",
            f"Unresolved linear integer/natural inference at `{description or role}`: available assumptions do not establish the goal.",
            "Check whether an assumption is missing or the statement is false; add intermediate algebraic/inequality steps.",
        )

    if "`decide` failed" in lower or "failed to synthesize" in lower and "decidable" in lower:
        return (
            "CERTIFICATE_FAILED",
            f"Exact computational certificate failed at `{description or role}`: proposition is either false or not decidable.",
            "Verify the concrete identity is true and contains no unbound symbolic variables.",
        )

    if "`grind` failed" in lower or "unsolved goals" in lower:
        if "/" in description:
            return (
                "MISSING_PROOF_OBLIGATION",
                f"Unresolved inference at `{description}`: check whether a nonzero denominator obligation (`denominator != 0`) or intermediate step is missing.",
                "Add an explicit assumption proving any denominator is nonzero, or break the step into smaller `have(...)` assertions.",
            )
        return (
            "UNRESOLVED_INFERENCE",
            f"Unresolved inference at `{description or role}`: the listed hypotheses do not establish the requested conclusion.",
            "Verify the statement is true, check for missing assumptions, or decompose into intermediate `have(...)` steps (e.g., `0 <= (a - b)^2`).",
        )

    return (
        "LEAN_VERIFICATION_ERROR",
        f"Formal verification failed at `{description or role}`: {raw_message.strip()}",
        "Inspect the targeted IR node and provide the missing mathematical justification or assumption.",
    )


def verify_lean_code(
    lean_code: str,
    theorem_name: str,
    source_map: SourceMap,
    repo_root: Path,
    out_path: Path | None = None,
    timeout_seconds: int = 45,
) -> VerificationResult:
    """Write Lean source and invoke the repository's actual Lean 4 compiler (`lake env lean`)."""
    temp_dir: tempfile.TemporaryDirectory[str] | None = None
    if out_path is None:
        temp_dir = tempfile.TemporaryDirectory(prefix="morph_verify_")
        lean_file = Path(temp_dir.name) / f"{theorem_name}.lean"
    else:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        lean_file = out_path

    lean_file.write_text(lean_code, encoding="utf-8")

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(lean_file)],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
    except FileNotFoundError as exc:
        if temp_dir is not None:
            temp_dir.cleanup()
        return VerificationResult(
            succeeded=False,
            exit_code=-1,
            stdout="",
            stderr=str(exc),
            diagnostics=[
                Diagnostic(
                    code="TOOLCHAIN_UNAVAILABLE",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Could not invoke Lean toolchain (`lake env lean`): {exc}",
                )
            ],
            lean_file=str(lean_file),
        )
    except subprocess.TimeoutExpired as exc:
        if temp_dir is not None:
            temp_dir.cleanup()
        # subprocess supplies bytes for partial output even in text mode.
        return VerificationResult(
            succeeded=False,
            exit_code=-1,
            stdout=(exc.stdout or b"").decode("utf-8", errors="replace"),
            stderr=(exc.stderr or b"").decode("utf-8", errors="replace") or "Lean verification timed out",
            diagnostics=[
                Diagnostic(
                    code="VERIFICATION_TIMEOUT",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Lean 4 verification exceeded {timeout_seconds}s timeout.",
                )
            ],
            lean_file=str(lean_file),
        )

    combined = "\n".join(p for p in (proc.stdout, proc.stderr) if p)
    diagnostics: list[Diagnostic] = []

    # Parse Lean diagnostics and map back via SourceMap -> IR node -> original source span
    for line in combined.splitlines():
        m = LEAN_DIAG_RE.match(line)
        if not m:
            continue
        sev_str = m.group("sev")
        if sev_str == "info":
            continue
        lean_line = int(m.group("line"))
        raw_msg = m.group("msg")
        entry = source_map.lookup_lean_line(lean_line)
        role = entry.role if entry else "unknown"
        desc = entry.description if entry else ""
        if sev_str == "warning":
            if "is not explicitly referenced" in raw_msg.lower() or "unused variable" in raw_msg.lower():
                code = "LEAN_UNUSED_BINDER"
                hint = "An unused hypothesis is valid; retain it when required by the intended statement."
            else:
                code = "LEAN_VERIFICATION_WARNING"
                hint = None
            math_msg = f"Lean warning at `{desc or role}`: {raw_msg.strip()}"
        else:
            code, math_msg, hint = translate_lean_error(raw_msg, role, desc)
        diagnostics.append(
            Diagnostic(
                code=code,
                severity=DiagnosticSeverity.ERROR if sev_str == "error" else DiagnosticSeverity.WARNING,
                message=math_msg,
                span=entry.source_span if entry else None,
                ir_node_id=entry.ir_node_id if entry else None,
                lean_line=lean_line,
                lean_message=raw_msg,
                repair_hint=hint,
            )
        )

    audit = audit_lean_source_and_output(lean_code, theorem_name, combined)
    elaborated_type = extract_elaborated_type(combined, theorem_name)
    if audit.forbidden_tokens:
        diagnostics.append(
            Diagnostic(
                code="FORBIDDEN_CONSTRUCT",
                severity=DiagnosticSeverity.ERROR,
                message=f"Soundness violation: forbidden construct(s) detected in Lean output: {', '.join(audit.forbidden_tokens)}.",
            )
        )
    if audit.forbidden_axioms:
        diagnostics.append(
            Diagnostic(
                code="FORBIDDEN_AXIOM",
                severity=DiagnosticSeverity.ERROR,
                message=f"Soundness violation: unacceptable axioms used by `{theorem_name}`: {', '.join(audit.forbidden_axioms)}.",
            )
        )

    target_elaborated = proc.returncode == 0 and elaborated_type is not None
    succeeded = proc.returncode == 0 and audit.clean and not any(
        d.severity == DiagnosticSeverity.ERROR for d in diagnostics
    )

    if temp_dir is not None:
        temp_dir.cleanup()

    return VerificationResult(
        succeeded=succeeded,
        exit_code=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
        diagnostics=diagnostics,
        axiom_audit=audit,
        lean_file=str(lean_file) if out_path is not None else None,
        elaborated_type=elaborated_type,
        target_elaborated=target_elaborated,
    )
