"""Certified Translation Certificate Builder.

Constructs a structured `Morph.Cert.StmtCert` linking the raw source `TheoremAST`
to the normalized lowered `ProofIR`, and renders Lean 4 verification obligations
checked directly by Lean's kernel against `Morph.Cert.validateStmtCert_sound`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from ..ast_nodes import (
    BinOp,
    Compare,
    Expr,
    IntLit,
    LogicOp,
    NotProp,
    PropExpr,
    PropLit,
    Quantifier,
    RatLit,
    TheoremAST,
    UnaryOp,
    Var,
)
from ..ir import ProofIR
from ..types import INT, NAT, RAT, REAL, MathType


@dataclass(frozen=True)
class TranslationCertificateBundle:
    """Emittable Lean 4 source/target/certificate terms for kernel validation."""

    supported: bool
    reason: str = ""
    src_lean: str = ""
    tgt_lean: str = ""
    cert_lean: str = ""
    binder_map: tuple[tuple[str, str], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "supported": self.supported,
            "reason": self.reason,
            "binder_map": [list(p) for p in self.binder_map],
            "src_lean": self.src_lean,
            "tgt_lean": self.tgt_lean,
            "cert_lean": self.cert_lean,
        }


def _ty_to_cert_names(ty: MathType) -> tuple[str, str, str] | None:
    if ty == NAT:
        return (".nat", ".nat", ".natToNat")
    if ty == INT:
        return (".int", ".int", ".intToInt")
    if ty in {RAT, REAL}:
        # Exact rational denotation certifies the ordered-field algebraic/order structure
        return (".rat", ".rat", ".ratToRat")
    return None


def _build_expr_cert(se: Expr, te: Expr) -> tuple[str, str, str] | None:
    """Return `(src_expr_lean, tgt_expr_lean, expr_cert_lean)` or `None` if outside fragment."""
    if isinstance(se, IntLit) and isinstance(te, IntLit) and se.value == te.value:
        if se.value >= 0:
            return (
                f"(.natLit {se.value})",
                f"(.ratVal ({te.value} : Rat))",
                ".natLit",
            )
        return (
            f"(.intLit ({se.value}))",
            f"(.ratVal ({te.value} : Rat))",
            ".intLit",
        )
    if isinstance(se, RatLit) and isinstance(te, RatLit):
        return (
            f"(.ratLit (({se.num} : Rat) / ({se.den} : Rat)))",
            f"(.ratVal (({te.num} : Rat) / ({te.den} : Rat)))",
            ".ratLit",
        )
    if isinstance(se, Var) and isinstance(te, Var):
        return (f'(.var "{se.name}")', f'(.var "{te.name}")', ".var")
    if isinstance(se, UnaryOp) and se.op == "neg" and isinstance(te, UnaryOp) and te.op == "neg":
        sub = _build_expr_cert(se.operand, te.operand)
        if sub is None:
            return None
        return (f"(.neg {sub[0]})", f"(.neg {sub[1]})", f"(.neg {sub[2]})")
    if isinstance(se, BinOp) and isinstance(te, BinOp):
        # Square `e ^ 2` -> `SourceExpr.sq` / `TargetExpr.pow2`
        if (
            se.op == "pow"
            and te.op == "pow"
            and isinstance(se.right, IntLit)
            and se.right.value == 2
            and isinstance(te.right, IntLit)
            and te.right.value == 2
        ):
            base = _build_expr_cert(se.left, te.left)
            if base is None:
                return None
            return (f"(.sq {base[0]})", f"(.pow2 {base[1]})", f"(.sqToPow2 {base[2]})")
        if se.op == te.op and se.op in {"add", "sub", "mul", "div"}:
            l = _build_expr_cert(se.left, te.left)
            r = _build_expr_cert(se.right, te.right)
            if l is None or r is None:
                return None
            return (
                f"(.{se.op} {l[0]} {r[0]})",
                f"(.{te.op} {l[1]} {r[1]})",
                f"(.{se.op} {l[2]} {r[2]})",
            )
    return None


def _build_prop_cert(sp: PropExpr, tp: PropExpr) -> tuple[str, str, str] | None:
    if isinstance(sp, PropLit) and isinstance(tp, PropLit) and sp.value == tp.value:
        ctor = ".trueP" if sp.value else ".falseP"
        return (ctor, ctor, ctor)
    if isinstance(sp, Compare) and isinstance(tp, Compare):
        if sp.op == "ge" and tp.op == "le":
            c1 = _build_expr_cert(sp.left, tp.right)
            c2 = _build_expr_cert(sp.right, tp.left)
            if c1 is None or c2 is None:
                return None
            return (
                f"(.rel .ge {c1[0]} {c2[0]})",
                f"(.rel .le {c2[1]} {c1[1]})",
                f"(.relFlipGe {c1[2]} {c2[2]})",
            )
        if sp.op == "gt" and tp.op == "lt":
            c1 = _build_expr_cert(sp.left, tp.right)
            c2 = _build_expr_cert(sp.right, tp.left)
            if c1 is None or c2 is None:
                return None
            return (
                f"(.rel .gt {c1[0]} {c2[0]})",
                f"(.rel .lt {c2[1]} {c1[1]})",
                f"(.relFlipGt {c1[2]} {c2[2]})",
            )
        if sp.op == tp.op and sp.op in {"eq", "ne", "lt", "le"}:
            c1 = _build_expr_cert(sp.left, tp.left)
            c2 = _build_expr_cert(sp.right, tp.right)
            if c1 is None or c2 is None:
                return None
            return (
                f"(.rel .{sp.op} {c1[0]} {c2[0]})",
                f"(.rel .{tp.op} {c1[1]} {c2[1]})",
                f"(.relDirect {c1[2]} {c2[2]})",
            )
    if isinstance(sp, NotProp) and isinstance(tp, NotProp):
        sub = _build_prop_cert(sp.operand, tp.operand)
        if sub is None:
            return None
        return (f"(.notP {sub[0]})", f"(.notP {sub[1]})", f"(.notP {sub[2]})")
    if isinstance(sp, LogicOp) and isinstance(tp, LogicOp) and sp.op == tp.op:
        ctor = {"and": "andP", "or": "orP", "implies": "impP", "iff": "iffP"}[sp.op]
        l = _build_prop_cert(sp.left, tp.left)
        r = _build_prop_cert(sp.right, tp.right)
        if l is None or r is None:
            return None
        return (f"(.{ctor} {l[0]} {r[0]})", f"(.{ctor} {l[1]} {r[1]})", f"(.{ctor} {l[2]} {r[2]})")
    if isinstance(sp, Quantifier) and isinstance(tp, Quantifier) and sp.quant == tp.quant:
        tys = _ty_to_cert_names(sp.var_type)
        tys_t = _ty_to_cert_names(tp.var_type)
        if tys is None or tys_t is None or tys != tys_t:
            return None
        body = _build_prop_cert(sp.body, tp.body)
        if body is None:
            return None
        qctor = "forallP" if sp.quant == "forall" else "existsP"
        return (
            f'(.{qctor} "{sp.var}" {tys[0]} {body[0]})',
            f'(.{qctor} "{tp.var}" {tys[1]} {body[1]})',
            f"(.{qctor} {tys[2]} {body[2]})",
        )
    return None


def build_translation_certificate(
    src_ast: TheoremAST,
    tgt_ir: ProofIR,
) -> TranslationCertificateBundle:
    """Build a Lean-verifiable `Morph.Cert.StmtCert` connecting raw `src_ast` to `tgt_ir`."""
    sp = src_ast.to_statement_prop()
    tp = tgt_ir.closed_statement()
    built = _build_prop_cert(sp, tp)
    if built is None:
        return TranslationCertificateBundle(
            supported=False,
            reason="Theorem uses constructs outside the certified arithmetic/first-order fragment (e.g., Mathlib spaces, matrices, finite sums, or abstract Prop variables).",
        )
    src_lean, tgt_lean, prop_cert_lean = built
    cert_lean = f"{{ initialBinders := [], propCert := {prop_cert_lean} }}"
    return TranslationCertificateBundle(
        supported=True,
        reason="Certified within Morph.Cert arithmetic/quantifier fragment.",
        src_lean=src_lean,
        tgt_lean=tgt_lean,
        cert_lean=cert_lean,
        binder_map=(),
    )
