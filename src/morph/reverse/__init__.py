"""MORPH Round 5 Reverse Compilation Subsystem.

Deterministic, LLM-independent reverse compilation pipeline:
  Verified Lean 4 Environment (`Lean.Environment` / `Lean.ConstantInfo` / `Lean.Expr`)
    -> Reverse Mathematical Semantics (`D_Lean` into shared MORPH AST / Typed IR)
    -> Curry-Howard Proof-Term & Tactic Certificate Decompiler (scoped derivations)
    -> Round 4+5 Reverse Linguistics & TeX/Markdown Exposition
    -> Independent Bidirectional Semantic & Round-Trip Verification
"""

from .status import ReconstructionKind, ReverseStatus, ReverseTrustLedger

__all__ = [
    "ReverseStatus",
    "ReconstructionKind",
    "ReverseTrustLedger",
]
