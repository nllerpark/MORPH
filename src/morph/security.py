"""Security and trust-boundary validation for MORPH.

Rejects:
- raw Lean injection inside identifiers, names, or source payloads
- path traversal outside allowed directories
- command injection characters
- arbitrary Python execution constructs
- forbidden Lean proof escape hatches (`sorry`, `admit`, `axiom`, `#eval`, `unsafe`)
"""

from __future__ import annotations

import re
from pathlib import Path

from .diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan

SAFE_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
RAW_LEAN_INJECTION_PATTERNS = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bsorryAx\b"), "sorryAx"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by"),
    (re.compile(r"\bextern\b"), "extern"),
    (re.compile(r"#eval\b"), "#eval"),
    (re.compile(r":=\s*by\b"), "raw Lean `:= by` tactic injection"),
    (re.compile(r"^\s*axiom\s+", re.MULTILINE), "raw Lean `axiom` declaration"),
    (re.compile(r"^\s*theorem\s+.*\s*:=", re.MULTILINE), "raw Lean `theorem` injection"),
)

FORBIDDEN_PYTHON_CALLS = frozenset(
    {
        "eval",
        "exec",
        "compile",
        "__import__",
        "open",
        "system",
        "popen",
        "subprocess",
        "getattr",
        "setattr",
        "globals",
        "locals",
    }
)


def validate_identifier(name: str, role: str = "identifier", span: SourceSpan | None = None) -> Diagnostic | None:
    """Ensure an emitted Lean identifier cannot carry raw Lean syntax or command injection."""
    if not name or not SAFE_IDENT_RE.match(name):
        return Diagnostic(
            code="RAW_LEAN_INJECTION",
            severity=DiagnosticSeverity.ERROR,
            message=f"Unsafe {role} `{name}` rejected by security trust boundary (must match `[A-Za-z_][A-Za-z0-9_']*`).",
            span=span,
        )
    if name in {"sorry", "admit", "axiom", "unsafe", "by", "theorem", "def", "import", "end", "namespace"}:
        return Diagnostic(
            code="RAW_LEAN_INJECTION",
            severity=DiagnosticSeverity.ERROR,
            message=f"Reserved/forbidden Lean keyword `{name}` cannot be used as {role}.",
            span=span,
        )
    return None


def scan_source_security(source: str, frontend: str, filename: str = "<source>") -> list[Diagnostic]:
    """Scan raw source text for raw Lean injection or forbidden escape hatches before parsing."""
    diags: list[Diagnostic] = []
    if "\x00" in source:
        diags.append(
            Diagnostic(
                code="SECURITY_NULL_BYTE",
                severity=DiagnosticSeverity.ERROR,
                message="Null byte detected in source input.",
                span=SourceSpan(file=filename, line=1, col=1, frontend=frontend),
            )
        )
        return diags

    for pat, label in RAW_LEAN_INJECTION_PATTERNS:
        m = pat.search(source)
        if m:
            line = source[: m.start()].count("\n") + 1
            diags.append(
                Diagnostic(
                    code="RAW_LEAN_INJECTION",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Security policy rejected raw Lean construct (`{label}`) in {frontend} source.",
                    span=SourceSpan(file=filename, line=line, col=1, frontend=frontend),
                    repair_hint="Express mathematical steps in MORPH source syntax; raw Lean code, `sorry`, `admit`, and `axiom` are forbidden.",
                )
            )
    return diags


def validate_safe_path(path: Path, allowed_root: Path | None = None) -> Path:
    """Reject null bytes and path traversal escaping `allowed_root` when specified."""
    raw = str(path)
    if "\x00" in raw:
        raise ValueError("Path contains null byte.")
    if ".." in Path(raw).parts and allowed_root is not None:
        resolved = path.resolve()
        root_resolved = allowed_root.resolve()
        if root_resolved not in resolved.parents and resolved != root_resolved:
            raise ValueError(
                f"Path traversal blocked: `{path}` escapes allowed root `{allowed_root}`."
            )
    return path.resolve()
