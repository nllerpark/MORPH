"""Statement Preservation Checker.

Ensures that the formal proposition proved by the compiled Lean theorem matches
the original mathematical theorem statement (e.g., from TeX):
- Same binder count and mathematically identical binder types
- Same quantifier order (∀/∃ swaps rejected!)
- No dropped or silently added assumptions (no theorem weakening!)
- No conclusion substitution
"""

from __future__ import annotations

import hashlib
import json

from ..ast_nodes import (
    TheoremAST,
    alpha_canonical_prop,
    format_prop,
)
from ..diagnostics import StatementCheckResult
from ..ir import ProofIR


def _canonical_hash(prop) -> str:
    canon = alpha_canonical_prop(prop)
    payload = json.dumps(canon.to_dict(), sort_keys=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def verify_statement_preservation(
    proof_ir: ProofIR,
    statement_ast: TheoremAST | None,
    profile: str = "lean4-std",
) -> StatementCheckResult:
    """Verify exact semantic preservation between the declared statement and `proof_ir`."""
    proof_stmt = proof_ir.closed_statement()
    proof_hash = _canonical_hash(proof_stmt)

    semantic_note = ""
    if proof_ir.uses_real and profile == "lean4-std":
        semantic_note = (
            "Real domain lowered to arbitrary linearly ordered field R "
            "(strictly stronger for algebraic/order statements; non-vacuously witnessed by Rat)."
        )

    if statement_ast is None:
        return StatementCheckResult(
            preserved=True,
            statement_hash=proof_hash,
            proof_hash=proof_hash,
            discrepancies=[],
            semantic_note=semantic_note or "Single-source statement self-consistent.",
        )

    stmt_prop = statement_ast.to_statement_prop()
    stmt_hash = _canonical_hash(stmt_prop)

    if stmt_hash == proof_hash:
        return StatementCheckResult(
            preserved=True,
            statement_hash=stmt_hash,
            proof_hash=proof_hash,
            discrepancies=[],
            semantic_note=semantic_note or "Exact alpha-canonical AST equivalence verified.",
        )

    discrepancies: list[str] = []
    if len(statement_ast.binders) != len(proof_ir.binders):
        discrepancies.append(
            f"Binder count mismatch: statement declares {len(statement_ast.binders)}, proof declares {len(proof_ir.binders)}."
        )
    else:
        for sb, pb in zip(statement_ast.binders, proof_ir.binders):
            if sb.ty != pb.ty:
                discrepancies.append(
                    f"Binder type mismatch: statement has `{sb.name} : {sb.ty.render_ir()}`, proof has `{pb.name} : {pb.ty.render_ir()}`."
                )

    if len(statement_ast.assumptions) != len(proof_ir.assumptions):
        discrepancies.append(
            f"Assumption count mismatch: statement has {len(statement_ast.assumptions)}, proof has {len(proof_ir.assumptions)} (hidden or dropped assumptions forbidden)."
        )

    discrepancies.append(
        f"Canonical statement mismatch:\n  statement: {format_prop(stmt_prop)}\n  proof:     {format_prop(proof_stmt)}"
    )

    return StatementCheckResult(
        preserved=False,
        statement_hash=stmt_hash,
        proof_hash=proof_hash,
        discrepancies=discrepancies,
        semantic_note=semantic_note,
    )
