"""Diagnostics, source locations, source maps, and strict soundness statuses."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any


class ProofStatus(str, Enum):
    """Distinct lifecycle statuses mandated by the MORPH soundness policy.

    PROVED requires both successful Lean 4 kernel verification AND a clean
    dependency/axiom/statement-preservation audit.
    """

    PARSED = "PARSED"
    TYPED = "TYPED"
    TESTED = "TESTED"
    COMPUTED = "COMPUTED"
    CONDITIONAL = "CONDITIONAL"
    OPEN = "OPEN"
    CERTIFIED = "CERTIFIED"
    PROVED = "PROVED"


class DiagnosticSeverity(str, Enum):
    ERROR = "error"
    WARNING = "warning"
    OBLIGATION = "obligation"
    INFO = "info"


@dataclass(frozen=True)
class SourceSpan:
    """Exact location in an original source document (Python, TeX, or Discourse)."""

    file: str = "<memory>"
    line: int = 1
    col: int = 1
    end_line: int = 1
    end_col: int = 1
    frontend: str = "unknown"
    snippet: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file,
            "line": self.line,
            "col": self.col,
            "end_line": self.end_line,
            "end_col": self.end_col,
            "frontend": self.frontend,
            "snippet": self.snippet,
        }

    def format_short(self) -> str:
        return f"{self.file}:{self.line}:{self.col}"


@dataclass(frozen=True)
class Diagnostic:
    """Structured compiler or verifier diagnostic translated into mathematical terms."""

    code: str
    severity: DiagnosticSeverity
    message: str
    span: SourceSpan | None = None
    ir_node_id: str | None = None
    lean_line: int | None = None
    lean_message: str | None = None
    repair_hint: str | None = None
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "code": self.code,
            "severity": self.severity.value,
            "message": self.message,
            "span": self.span.to_dict() if self.span else None,
            "ir_node_id": self.ir_node_id,
            "lean_line": self.lean_line,
            "lean_message": self.lean_message,
            "repair_hint": self.repair_hint,
            "details": self.details,
        }


@dataclass(frozen=True)
class SourceMapEntry:
    """Maps a range of generated Lean 4 lines to an IR node and original source span."""

    lean_start_line: int
    lean_end_line: int
    ir_node_id: str
    role: str
    source_span: SourceSpan | None = None
    description: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "lean_start_line": self.lean_start_line,
            "lean_end_line": self.lean_end_line,
            "ir_node_id": self.ir_node_id,
            "role": self.role,
            "source_span": self.source_span.to_dict() if self.source_span else None,
            "description": self.description,
        }


@dataclass
class SourceMap:
    """Bi-directional index between generated Lean lines, IR nodes, and source spans."""

    entries: list[SourceMapEntry] = field(default_factory=list)

    def add(
        self,
        lean_start_line: int,
        lean_end_line: int,
        ir_node_id: str,
        role: str,
        source_span: SourceSpan | None = None,
        description: str = "",
    ) -> None:
        self.entries.append(
            SourceMapEntry(
                lean_start_line=lean_start_line,
                lean_end_line=lean_end_line,
                ir_node_id=ir_node_id,
                role=role,
                source_span=source_span,
                description=description,
            )
        )

    def lookup_lean_line(self, line: int) -> SourceMapEntry | None:
        """Return the innermost source map entry covering `line`."""
        matches = [
            e for e in self.entries if e.lean_start_line <= line <= e.lean_end_line
        ]
        if not matches:
            return None
        matches.sort(key=lambda e: (e.lean_end_line - e.lean_start_line, -e.lean_start_line))
        return matches[0]

    def to_dict(self) -> list[dict[str, Any]]:
        return [e.to_dict() for e in self.entries]


ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_LEAN_AXIOMS = frozenset({"sorryAx"})


@dataclass
class AxiomAudit:
    """Result of auditing Lean `#print axioms` and scanning for forbidden constructs."""

    theorem_name: str
    axioms: list[str] = field(default_factory=list)
    forbidden_axioms: list[str] = field(default_factory=list)
    forbidden_tokens: list[str] = field(default_factory=list)
    clean: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem_name": self.theorem_name,
            "axioms": self.axioms,
            "forbidden_axioms": self.forbidden_axioms,
            "forbidden_tokens": self.forbidden_tokens,
            "clean": self.clean,
        }


@dataclass
class TrustStages:
    """Five-stage trust boundary mandated by Round 2 security & soundness policy.

    Stages are tracked independently and never collapsed into a single boolean:
    - SOURCE_VALIDATED: security scan + frontend parse succeeded
    - IR_VALIDATED: type check + semantic hazard audit + scoped dependency scheduling succeeded
    - TARGET_ELABORATED: Lean 4 compiler elaborated the generated theorem without error
    - KERNEL_VERIFIED: Lean kernel accepted the proof AND axiom/forbidden-token audit is clean
    - SEMANTICALLY_CERTIFIED: independent elaborated-Lean statement audit + preservation check passed
    """

    source_validated: bool = False
    ir_validated: bool = False
    target_elaborated: bool = False
    kernel_verified: bool = False
    semantically_certified: bool = False

    def highest_stage(self) -> str:
        if self.semantically_certified:
            return "SEMANTICALLY_CERTIFIED"
        if self.kernel_verified:
            return "KERNEL_VERIFIED"
        if self.target_elaborated:
            return "TARGET_ELABORATED"
        if self.ir_validated:
            return "IR_VALIDATED"
        if self.source_validated:
            return "SOURCE_VALIDATED"
        return "UNVALIDATED"

    def to_dict(self) -> dict[str, Any]:
        return {
            "SOURCE_VALIDATED": self.source_validated,
            "IR_VALIDATED": self.ir_validated,
            "TARGET_ELABORATED": self.target_elaborated,
            "KERNEL_VERIFIED": self.kernel_verified,
            "SEMANTICALLY_CERTIFIED": self.semantically_certified,
            "highest_stage": self.highest_stage(),
        }


@dataclass
class StatementCheckResult:
    """Result of verifying that the compiled proof preserves the source theorem statement."""

    preserved: bool
    statement_hash: str
    proof_hash: str
    discrepancies: list[str] = field(default_factory=list)
    semantic_note: str = ""
    elaborated_lean_type: str | None = None
    independent_audit_passed: bool = False
    equivalence_certified: bool = False
    hazards: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "preserved": self.preserved,
            "statement_hash": self.statement_hash,
            "proof_hash": self.proof_hash,
            "discrepancies": self.discrepancies,
            "semantic_note": self.semantic_note,
            "elaborated_lean_type": self.elaborated_lean_type,
            "independent_audit_passed": self.independent_audit_passed,
            "equivalence_certified": self.equivalence_certified,
            "hazards": self.hazards,
        }
