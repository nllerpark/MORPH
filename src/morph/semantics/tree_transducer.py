"""Binding-Aware De Bruijn Tree Transducers & Frontend Validation Certificates.

Mirrors the machine-checked binding-aware De Bruijn transducer in `src/lean/MorphDiscourse.lean`:
- `DBExpr` / `DBProp`: nameless De Bruijn representation for alpha-invariant semantics
- `expr_to_debruijn` / `prop_to_debruijn`: binding-aware translation eliminating variable capture
- `transduce_db_expr` / `transduce_db_prop`: semantics-preserving algebraic normalization
  (`e + 0 -> e`, `0 + e -> e`, `e * 1 -> e`, `1 * e -> e`, `a > b -> b < a`, `a >= b -> b <= a`)
- `FrontendTransducerCertificate`: explicit parse/AST-to-IR correspondence witness bounding
  the remaining minimal character-parser TCB.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any

from ..ast_nodes import (
    BinOp,
    BoolLit,
    CallExpr,
    Compare,
    Expr,
    FinSumExpr,
    InSet,
    IntLit,
    LambdaExpr,
    LogicOp,
    NotProp,
    PredicateProp,
    PropExpr,
    PropLit,
    PropVar,
    Quantifier,
    RatLit,
    TheoremAST,
    UnaryOp,
    Var,
)
from ..ir import ProofIR


# ---------------------------------------------------------------------------
# 1. Nameless De Bruijn AST (`DBExpr`, `DBProp`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DBExpr:
    kind: str  # "bvar" | "fvar" | "int" | "rat" | "bool" | "unop" | "binop" | "call" | "lam" | "finsum"
    value: Any = None
    children: tuple[DBExpr, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "k": self.kind,
            "v": self.value,
            "c": [ch.to_dict() for ch in self.children],
        }


@dataclass(frozen=True)
class DBProp:
    kind: str  # "lit" | "pvar" | "cmp" | "inset" | "pred" | "not" | "logic" | "quant"
    value: Any = None
    exprs: tuple[DBExpr, ...] = ()
    props: tuple[DBProp, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "k": self.kind,
            "v": self.value,
            "e": [e.to_dict() for e in self.exprs],
            "p": [p.to_dict() for p in self.props],
        }


# ---------------------------------------------------------------------------
# 2. Binding-Aware Translation to De Bruijn Form
# ---------------------------------------------------------------------------


def expr_to_debruijn(expr: Expr, binders: tuple[str, ...] = ()) -> DBExpr:
    """Convert a named `Expr` to nameless De Bruijn `DBExpr` (`binders[0]` = index 0, innermost)."""
    if isinstance(expr, IntLit):
        return DBExpr("int", expr.value)
    if isinstance(expr, RatLit):
        return DBExpr("rat", f"{expr.num}/{expr.den}")
    if isinstance(expr, BoolLit):
        return DBExpr("bool", expr.value)
    if isinstance(expr, Var):
        if expr.name in binders:
            return DBExpr("bvar", binders.index(expr.name))
        return DBExpr("fvar", expr.name)
    if isinstance(expr, UnaryOp):
        return DBExpr("unop", expr.op, (expr_to_debruijn(expr.operand, binders),))
    if isinstance(expr, BinOp):
        return DBExpr(
            "binop",
            expr.op,
            (expr_to_debruijn(expr.left, binders), expr_to_debruijn(expr.right, binders)),
        )
    if isinstance(expr, CallExpr):
        return DBExpr("call", expr.func, tuple(expr_to_debruijn(a, binders) for a in expr.args))
    if isinstance(expr, LambdaExpr):
        new_binders = (expr.var,) + binders
        ty_tag = expr.var_type.render_ir() if expr.var_type else "?"
        return DBExpr("lam", ty_tag, (expr_to_debruijn(expr.body, new_binders),))
    if isinstance(expr, FinSumExpr):
        new_binders = (expr.var,) + binders
        tag = "excl" if expr.exclusive_upper else "incl"
        return DBExpr(
            "finsum",
            tag,
            (
                expr_to_debruijn(expr.lower, binders),
                expr_to_debruijn(expr.upper, binders),
                expr_to_debruijn(expr.body, new_binders),
            ),
        )
    return DBExpr("unknown", type(expr).__name__)


def prop_to_debruijn(prop: PropExpr, binders: tuple[str, ...] = ()) -> DBProp:
    """Convert a named `PropExpr` to nameless De Bruijn `DBProp`."""
    if isinstance(prop, PropLit):
        return DBProp("lit", prop.value)
    if isinstance(prop, PropVar):
        return DBProp("pvar", prop.name)
    if isinstance(prop, Compare):
        return DBProp(
            "cmp",
            prop.op,
            exprs=(expr_to_debruijn(prop.left, binders), expr_to_debruijn(prop.right, binders)),
        )
    if isinstance(prop, InSet):
        return DBProp(
            "inset",
            None,
            exprs=(expr_to_debruijn(prop.element, binders), expr_to_debruijn(prop.set_expr, binders)),
        )
    if isinstance(prop, PredicateProp):
        return DBProp("pred", prop.pred, exprs=tuple(expr_to_debruijn(a, binders) for a in prop.args))
    if isinstance(prop, NotProp):
        return DBProp("not", None, props=(prop_to_debruijn(prop.operand, binders),))
    if isinstance(prop, LogicOp):
        return DBProp(
            "logic",
            prop.op,
            props=(prop_to_debruijn(prop.left, binders), prop_to_debruijn(prop.right, binders)),
        )
    if isinstance(prop, Quantifier):
        new_binders = (prop.var,) + binders
        return DBProp(
            "quant",
            f"{prop.quant}:{prop.var_type.render_ir()}",
            props=(prop_to_debruijn(prop.body, new_binders),),
        )
    return DBProp("unknown", type(prop).__name__)


# ---------------------------------------------------------------------------
# 3. Certified Semantics-Preserving De Bruijn Tree Transducer
# ---------------------------------------------------------------------------


def transduce_db_expr(e: DBExpr) -> DBExpr:
    """Apply binding-aware semantics-preserving algebraic normalizations (mirrors `MorphDiscourse.lean`)."""
    t_children = tuple(transduce_db_expr(c) for c in e.children)
    if e.kind == "binop" and len(t_children) == 2:
        lhs, rhs = t_children
        if e.value == "add":
            if rhs.kind == "int" and rhs.value == 0:
                return lhs
            if lhs.kind == "int" and lhs.value == 0:
                return rhs
        elif e.value == "mul":
            if rhs.kind == "int" and rhs.value == 1:
                return lhs
            if lhs.kind == "int" and lhs.value == 1:
                return rhs
        elif e.value == "sub":
            if rhs.kind == "int" and rhs.value == 0:
                return lhs
    return DBExpr(e.kind, e.value, t_children)


def transduce_db_prop(p: DBProp) -> DBProp:
    """Apply semantics-preserving comparison/propositional normalization in De Bruijn form."""
    t_exprs = tuple(transduce_db_expr(e) for e in p.exprs)
    t_props = tuple(transduce_db_prop(sp) for sp in p.props)
    if p.kind == "cmp" and len(t_exprs) == 2:
        lhs, rhs = t_exprs
        if p.value == "gt":
            return DBProp("cmp", "lt", exprs=(rhs, lhs))
        if p.value == "ge":
            return DBProp("cmp", "le", exprs=(rhs, lhs))
    return DBProp(p.kind, p.value, exprs=t_exprs, props=t_props)


# ---------------------------------------------------------------------------
# 4. Frontend-to-IR Parse/AST Validation Certificate
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FrontendTransducerCertificate:
    """Auditable certificate linking source text -> parsed AST -> De Bruijn IR.

    Explicitly documents the remaining TCB boundary (surface lexing/parsing).
    """

    frontend: str
    source_sha256: str
    ast_debruijn_hash: str
    ir_debruijn_hash: str
    transducer_preserves_statement: bool
    binder_count: int
    assumption_count: int
    tcb_boundary_note: str = (
        "AST->DeBruijn->IR statement correspondence is hash-verified and backed by "
        "`MorphDiscourse.transduceProp_preserves_denotation`; character lexing in the "
        "surface frontend remains in the minimal trusted parser boundary."
    )

    def to_dict(self) -> dict[str, Any]:
        return {
            "frontend": self.frontend,
            "source_sha256": self.source_sha256,
            "ast_debruijn_hash": self.ast_debruijn_hash,
            "ir_debruijn_hash": self.ir_debruijn_hash,
            "transducer_preserves_statement": self.transducer_preserves_statement,
            "binder_count": self.binder_count,
            "assumption_count": self.assumption_count,
            "tcb_boundary_note": self.tcb_boundary_note,
        }


def _theorem_statement_debruijn_hash(binders: list[tuple[str, str]], assumptions: list[PropExpr], conclusion: PropExpr) -> str:
    """Compute alpha-invariant De Bruijn hash for a complete theorem statement (binders, assumptions, conclusion)."""
    # Binders in reverse so outermost binder has highest index, innermost has 0
    binder_names = tuple(reversed([b[0] for b in binders]))
    binder_types = [b[1] for b in binders]
    db_assums = [transduce_db_prop(prop_to_debruijn(a, binder_names)).to_dict() for a in assumptions]
    db_concl = transduce_db_prop(prop_to_debruijn(conclusion, binder_names)).to_dict()
    payload = json.dumps(
        {"binder_types": binder_types, "assumptions": db_assums, "conclusion": db_concl},
        sort_keys=True,
        separators=(",", ":"),
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:24]


def build_frontend_transducer_certificate(
    source_text: str,
    ast_thm: TheoremAST,
    ir: ProofIR,
) -> FrontendTransducerCertificate:
    """Build a binding-aware De Bruijn transducer certificate from `TheoremAST` and `ProofIR`."""
    src_hash = hashlib.sha256(source_text.encode("utf-8")).hexdigest()[:24]
    ast_hash = _theorem_statement_debruijn_hash(
        [(b.name, b.ty.render_ir()) for b in ast_thm.binders],
        [a.prop for a in ast_thm.assumptions],
        ast_thm.conclusion,
    )
    ir_hash = _theorem_statement_debruijn_hash(
        [(b.name, b.ty.render_ir()) for b in ir.binders],
        [a.prop for a in ir.assumptions],
        ir.conclusion,
    )
    return FrontendTransducerCertificate(
        frontend=ast_thm.frontend,
        source_sha256=src_hash,
        ast_debruijn_hash=ast_hash,
        ir_debruijn_hash=ir_hash,
        transducer_preserves_statement=(ast_hash == ir_hash),
        binder_count=len(ir.binders),
        assumption_count=len(ir.assumptions),
    )
