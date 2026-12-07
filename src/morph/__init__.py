"""MORPH: Multi-Frontend Mathematical Proof Compiler.

Semantics-preserving source-to-source compiler:
    Python + TeX + Controlled Mathematical Discourse
        -> Mathematical AST
        -> Typed Proof IR (SSA proof values + lexical scopes)
        -> Proof Dependency Analysis & Scheduling
        -> Lowering Passes
        -> Standard Lean 4 Source
        -> Existing Lean 4 Compiler & Kernel
"""

from .diagnostics import (
    AxiomAudit,
    Diagnostic,
    DiagnosticSeverity,
    ProofStatus,
    SourceMap,
    SourceMapEntry,
    SourceSpan,
)
from .pipeline import CompilationResult, MorphCompiler

__all__ = [
    "AxiomAudit",
    "CompilationResult",
    "Diagnostic",
    "DiagnosticSeverity",
    "MorphCompiler",
    "ProofStatus",
    "SourceMap",
    "SourceMapEntry",
    "SourceSpan",
]
