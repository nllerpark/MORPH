"""Compiler analysis, lowering, dependency scheduling, and statement preservation passes."""

from .dependency import analyze_and_schedule
from .env_index import TheoremIndex
from .lowering import lower_ast_to_ir
from .statement_check import verify_statement_preservation
from .theorem_registry import TheoremEntry, TheoremRegistry
from .typecheck import typecheck_ir

__all__ = [
    "TheoremEntry",
    "TheoremIndex",
    "TheoremRegistry",
    "analyze_and_schedule",
    "lower_ast_to_ir",
    "typecheck_ir",
    "verify_statement_preservation",
]
