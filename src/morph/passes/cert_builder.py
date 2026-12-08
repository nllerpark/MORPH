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
    CallExpr,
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
from ..types import INT, NAT, RAT, REAL, Mat2Type, MathType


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


# ---------------------------------------------------------------------------
# Round 8 M3: certified exact 2x2 matrix fragment (Morph.MatCert)
# ---------------------------------------------------------------------------

# Exact entry types with kernel-computable arithmetic instances in lean-core.
# Real/Complex entries require additional field infrastructure and are an
# explicitly unsupported case in fragment v1.
_MATRIX_ELEM_TYPES = (INT, NAT, RAT)

_MAT_BINOP_CERT = {"add": "madd", "sub": "msub", "mul": "mmul"}
_SCAL_BINOP_CERT = {"add": "sadd", "mul": "smul"}
_MAT_PROP_LOGIC = {"and": "andP", "or": "orP", "implies": "impP", "iff": "iffP"}


@dataclass(frozen=True)
class MatrixCertificateBundle:
    """Emittable Lean 4 source/target/certificate terms for the exact matrix fragment.

    Unlike the scalar bundle, the matrix bundle additionally records the entry
    type (`elem_lean`) because `Morph.MatCert.MatProp` is parametric in the
    entry type.  The certificate itself is name-erased and monomorphic: the
    executable validator derives the binder correspondence from the shared
    `forallMat` structure of source and target propositions.
    """

    supported: bool
    reason: str = ""
    elem_lean: str = ""
    src_lean: str = ""
    tgt_lean: str = ""
    cert_lean: str = ""
    binder_map: tuple[tuple[str, str], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "supported": self.supported,
            "reason": self.reason,
            "elem": self.elem_lean,
            "binder_map": [list(p) for p in self.binder_map],
            "src_lean": self.src_lean,
            "tgt_lean": self.tgt_lean,
            "cert_lean": self.cert_lean,
        }


def _frag_type(e: Expr, env: dict[str, MathType]) -> MathType | None:
    """Infer the MORPH type of a fragment expression under binder `env`.

    Returns `None` for every construct outside the certified fragment
    (literals, `mat2` constructors, general dimensions, analytic functions,
    finite sums, unknown applications).
    """
    if isinstance(e, Var):
        if e.name in env:
            return env[e.name]
        return e.ty
    if isinstance(e, BinOp) and e.op in {"add", "sub", "mul"}:
        lt = _frag_type(e.left, env)
        rt = _frag_type(e.right, env)
        if isinstance(lt, Mat2Type) and lt == rt:
            return lt
        if lt is not None and lt == rt and lt in _MATRIX_ELEM_TYPES:
            return lt
        return None
    if isinstance(e, CallExpr):
        if e.func in {"det", "trace"} and len(e.args) == 1:
            at = _frag_type(e.args[0], env)
            return at.elem if isinstance(at, Mat2Type) else None
        if e.func == "transpose" and len(e.args) == 1:
            at = _frag_type(e.args[0], env)
            return at if isinstance(at, Mat2Type) else None
    return None


def _build_mat_expr_cert(
    se: Expr,
    te: Expr,
    env_s: dict[str, MathType],
    env_t: dict[str, MathType],
    *,
    matrix: bool,
) -> tuple[str, str, str] | None:
    """Return `(src_expr_lean, tgt_expr_lean, expr_cert_lean)` or `None`.

    `matrix=True` builds a `MatExpr` fragment term, `matrix=False` builds a
    `ScalExpr` fragment term.  Variable leaves are checked against the binder
    environments; entry types must match exactly between source and target.
    """
    if matrix:
        if isinstance(se, Var) and isinstance(te, Var):
            ts = env_s.get(se.name)
            tt = env_t.get(te.name)
            if not isinstance(ts, Mat2Type) or not isinstance(tt, Mat2Type) or ts != tt:
                return None
            return (f'(.mvar "{se.name}")', f'(.mvar "{te.name}")', ".mvar")
        if (
            isinstance(se, BinOp)
            and isinstance(te, BinOp)
            and se.op == te.op
            and se.op in _MAT_BINOP_CERT
        ):
            l = _build_mat_expr_cert(se.left, te.left, env_s, env_t, matrix=True)
            r = _build_mat_expr_cert(se.right, te.right, env_s, env_t, matrix=True)
            if l is None or r is None:
                return None
            ctor = _MAT_BINOP_CERT[se.op]
            return (
                f"(.{ctor} {l[0]} {r[0]})",
                f"(.{ctor} {l[1]} {r[1]})",
                f"(.{ctor} {l[2]} {r[2]})",
            )
        if isinstance(se, CallExpr) and isinstance(te, CallExpr):
            if se.func == "transpose" and te.func == "transpose" and len(se.args) == 1 and len(te.args) == 1:
                inner = _build_mat_expr_cert(se.args[0], te.args[0], env_s, env_t, matrix=True)
                if inner is None:
                    return None
                return (f"(.mtr {inner[0]})", f"(.mtr {inner[1]})", f"(.mtr {inner[2]})")
        return None
    # scalar fragment: scalars arise only from det/trace and scalar +/*
    if isinstance(se, CallExpr) and isinstance(te, CallExpr):
        if se.func == "det" and te.func == "det" and len(se.args) == 1 and len(te.args) == 1:
            inner = _build_mat_expr_cert(se.args[0], te.args[0], env_s, env_t, matrix=True)
            if inner is None:
                return None
            return (f"(.sdet {inner[0]})", f"(.sdet {inner[1]})", f"(.sdet {inner[2]})")
        if se.func == "trace" and te.func == "trace" and len(se.args) == 1 and len(te.args) == 1:
            inner = _build_mat_expr_cert(se.args[0], te.args[0], env_s, env_t, matrix=True)
            if inner is None:
                return None
            return (f"(.strace {inner[0]})", f"(.strace {inner[1]})", f"(.strace {inner[2]})")
    if (
        isinstance(se, BinOp)
        and isinstance(te, BinOp)
        and se.op == te.op
        and se.op in _SCAL_BINOP_CERT
    ):
        l = _build_mat_expr_cert(se.left, te.left, env_s, env_t, matrix=False)
        r = _build_mat_expr_cert(se.right, te.right, env_s, env_t, matrix=False)
        if l is None or r is None:
            return None
        ctor = _SCAL_BINOP_CERT[se.op]
        return (
            f"(.{ctor} {l[0]} {r[0]})",
            f"(.{ctor} {l[1]} {r[1]})",
            f"(.{ctor} {l[2]} {r[2]})",
        )
    return None


def _build_mat_prop_cert(
    sp: PropExpr,
    tp: PropExpr,
    env_s: dict[str, MathType],
    env_t: dict[str, MathType],
    elem: MathType | None,
) -> tuple[str, str, str, MathType | None] | None:
    """Return `(src_prop_lean, tgt_prop_lean, prop_cert_lean, elem)` or `None`.

    `elem` is the shared entry type of all `Mat2` binders seen so far; it is
    fixed by the first binder and every subsequent binder must agree exactly.
    """
    if isinstance(sp, Quantifier) and isinstance(tp, Quantifier):
        if sp.quant != tp.quant or sp.quant != "forall":
            return None
        if not isinstance(sp.var_type, Mat2Type) or not isinstance(tp.var_type, Mat2Type):
            return None
        if sp.var_type != tp.var_type:
            return None
        if sp.var_type.elem not in _MATRIX_ELEM_TYPES:
            return None
        if elem is None:
            elem = sp.var_type.elem
        elif elem != sp.var_type.elem:
            return None
        env_s2 = dict(env_s)
        env_t2 = dict(env_t)
        env_s2[sp.var] = sp.var_type
        env_t2[tp.var] = tp.var_type
        body = _build_mat_prop_cert(sp.body, tp.body, env_s2, env_t2, elem)
        if body is None:
            return None
        return (
            f'(.forallMat "{sp.var}" {body[0]})',
            f'(.forallMat "{tp.var}" {body[1]})',
            f"(.forallMat {body[2]})",
            elem,
        )
    if (
        isinstance(sp, LogicOp)
        and isinstance(tp, LogicOp)
        and sp.op == tp.op
        and sp.op in _MAT_PROP_LOGIC
    ):
        l = _build_mat_prop_cert(sp.left, tp.left, env_s, env_t, elem)
        r = _build_mat_prop_cert(sp.right, tp.right, env_s, env_t, elem)
        if l is None or r is None:
            return None
        ctor = _MAT_PROP_LOGIC[sp.op]
        return (
            f"(.{ctor} {l[0]} {r[0]})",
            f"(.{ctor} {l[1]} {r[1]})",
            f"(.{ctor} {l[2]} {r[2]})",
            l[3],
        )
    if isinstance(sp, NotProp) and isinstance(tp, NotProp):
        sub = _build_mat_prop_cert(sp.operand, tp.operand, env_s, env_t, elem)
        if sub is None:
            return None
        return (f"(.notP {sub[0]})", f"(.notP {sub[1]})", f"(.notP {sub[2]})", sub[3])
    if isinstance(sp, Compare) and isinstance(tp, Compare) and sp.op == "eq" and tp.op == "eq":
        lst = _frag_type(sp.left, env_s)
        ltt = _frag_type(tp.left, env_t)
        rst = _frag_type(sp.right, env_s)
        rtt = _frag_type(tp.right, env_t)
        if lst is None or ltt is None or rst is None or rtt is None:
            return None
        if lst != ltt or rst != rtt:
            return None
        matrix = isinstance(lst, Mat2Type)
        if matrix != isinstance(rst, Mat2Type):
            return None
        if lst != rst:
            return None
        l = _build_mat_expr_cert(sp.left, tp.left, env_s, env_t, matrix=matrix)
        r = _build_mat_expr_cert(sp.right, tp.right, env_s, env_t, matrix=matrix)
        if l is None or r is None:
            return None
        ctor = "meq" if matrix else "seq"
        return (
            f"(.{ctor} {l[0]} {r[0]})",
            f"(.{ctor} {l[1]} {r[1]})",
            f"(.{ctor} {l[2]} {r[2]})",
            elem,
        )
    return None


def _matrix_binder_pairs(sp: PropExpr, tp: PropExpr) -> list[tuple[str, str]]:
    """Collect the (source, target) forall-binder correspondence, outermost first."""
    pairs: list[tuple[str, str]] = []
    while (
        isinstance(sp, Quantifier)
        and isinstance(tp, Quantifier)
        and sp.quant == "forall"
        and tp.quant == "forall"
    ):
        pairs.append((sp.var, tp.var))
        sp = sp.body
        tp = tp.body
    return pairs


_MATRIX_UNSUPPORTED_REASON = (
    "Theorem uses constructs outside the certified exact 2x2 matrix fragment v1 "
    "(Mat2 binders over Int/Nat/Rat entries; entrywise +, -, *; transpose, det, trace; "
    "scalar +, *; matrix and scalar equalities; and/or/not/implies/iff; forall binders. "
    "Matrix literals, general dimensions, mixed or Real/Complex entry types, scalar "
    "literals, subspaces, linear maps, finite sums, and analytic functions are "
    "explicitly unsupported."
)


def build_matrix_translation_certificate(
    src_ast: TheoremAST,
    tgt_ir: ProofIR,
) -> MatrixCertificateBundle:
    """Build a Lean-verifiable `Morph.MatCert.MatStmtCert` for the exact 2x2 fragment.

    Walks `src_ast.to_statement_prop()` and `tgt_ir.closed_statement()` in
    parallel.  Every returned certificate obligation is checked directly by
    Lean's kernel against `Morph.MatCert.validateMatStmtCert_sound` (an
    independent compositional denotational model of 2x2 matrices); a `None`
    result means "outside the certified fragment", never "the statement is
    false".
    """
    sp = src_ast.to_statement_prop()
    tp = tgt_ir.closed_statement()
    built = _build_mat_prop_cert(sp, tp, {}, {}, None)
    if built is None or built[3] is None:
        return MatrixCertificateBundle(supported=False, reason=_MATRIX_UNSUPPORTED_REASON)
    src_lean, tgt_lean, prop_cert_lean, elem = built
    cert_lean = f"{{ propCert := {prop_cert_lean} }}"
    return MatrixCertificateBundle(
        supported=True,
        reason="Certified within Morph.MatCert exact 2x2 matrix fragment v1.",
        elem_lean=elem.render_lean(profile="lean-core"),
        src_lean=src_lean,
        tgt_lean=tgt_lean,
        cert_lean=cert_lean,
        binder_map=tuple(_matrix_binder_pairs(sp, tp)),
    )
