"""Independent Source-to-Lean Statement Oracle for Kernel-Checked `P ↔ Q` Certificates.

Deliberately separate from `src/morph/backend/lean_emitter.py`: traverses the raw
`TheoremAST` independently without sharing emitter state or IR lowering, producing
an independent Lean proposition `P_oracle` so Lean's kernel can check:

    theorem <name>_stmt_iff ... : (P_oracle) ↔ (Q_emitted) := by ...

A silent lowering distortion in `lean_emitter.py` will cause Lean's kernel to reject
`<name>_stmt_iff`!
"""

from __future__ import annotations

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
from ..types import (
    INT,
    NAT,
    RAT,
    REAL,
    MathType,
)


def _oracle_type(ty: MathType, profile: str, real_param: str = "R") -> str:
    return ty.render_lean(profile=profile, real_param=real_param)


def _oracle_expr(e: Expr, profile: str, uses_real: bool, real_param: str = "R") -> str:
    is_ml = profile == "lean-mathlib"
    if isinstance(e, IntLit):
        return f"({e.value})" if e.value < 0 else str(e.value)
    if isinstance(e, RatLit):
        ty = ("ℝ" if is_ml else real_param) if uses_real else "Rat"
        return f"(({e.num} : {ty}) / ({e.den} : {ty}))"
    if isinstance(e, BoolLit):
        return "true" if e.value else "false"
    if isinstance(e, Var):
        return e.name
    if isinstance(e, UnaryOp):
        return f"(-({_oracle_expr(e.operand, profile, uses_real, real_param)}))"
    if isinstance(e, BinOp):
        op = {"add": "+", "sub": "-", "mul": "*", "div": "/", "pow": "^"}[e.op]
        l = _oracle_expr(e.left, profile, uses_real, real_param)
        r = _oracle_expr(e.right, profile, uses_real, real_param)
        return f"({l} {op} {r})"
    if isinstance(e, LambdaExpr):
        return f"(fun {e.var} => {_oracle_expr(e.body, profile, uses_real, real_param)})"
    if isinstance(e, CallExpr):
        args = [_oracle_expr(a, profile, uses_real, real_param) for a in e.args]
        if e.func == "det":
            return f"(Matrix.det {args[0]})" if is_ml else f"(Morph.Mat2.det {args[0]})"
        if e.func == "trace":
            return f"(Matrix.trace {args[0]})" if is_ml else f"(Morph.Mat2.trace {args[0]})"
        if e.func == "transpose":
            return f"(Matrix.transpose {args[0]})" if is_ml else f"(Morph.Mat2.transpose {args[0]})"
        if e.func == "conj_transpose":
            return f"(Matrix.conjTranspose {args[0]})"
        if e.func == "mat2":
            return f"(Morph.Mat2.mk {' '.join(args)})"
        if e.func == "inner":
            return f"(inner ℝ {args[0]} {args[1]})"
        if e.func in {"norm", "op_norm"}:
            return f"(‖{args[0]}‖)"
        if e.func == "abs":
            return f"(|{args[0]}|)"
        if e.func == "smul":
            return f"({args[0]} • {args[1]})"
        if e.func == "conj":
            return f"(starRingEnd ℂ {args[0]})"
        if e.func == "re":
            return f"({args[0]}).re"
        if e.func == "im":
            return f"({args[0]}).im"
        if e.func == "norm_sq":
            return f"(Complex.normSq {args[0]})"
        if e.func == "real_cast":
            return f"(({args[0]} : ℝ))"
        if e.func == "proj":
            return f"({args[0]}.starProjection {args[1]})"
        if e.func == "comp":
            return f"({args[0]}.comp {args[1]})"
        if e.func == "union":
            return f"({args[0]} ∪ {args[1]})"
        if e.func == "inv":
            return f"({args[0]})⁻¹"
        if e.func == "one":
            return "1"
        if e.func == "zero":
            return "0"
        return f"({e.func} {' '.join(args)})"
    if isinstance(e, FinSumExpr):
        u = _oracle_expr(e.upper, profile, uses_real, real_param)
        b = _oracle_expr(e.body, profile, uses_real, real_param)
        if is_ml:
            rng = f"(Finset.range {u})" if e.exclusive_upper else f"(Finset.range ({u} + 1))"
            return f"(Finset.sum {rng} (fun {e.var} => {b}))"
        return f"(Morph.finSumNat {u} (fun {e.var} => {b}))"
    raise ValueError(f"Oracle cannot render {e!r}")


def _oracle_prop(
    p: PropExpr,
    profile: str,
    uses_real: bool,
    env: dict[str, MathType],
    real_param: str = "R",
) -> str:
    is_ml = profile == "lean-mathlib"
    if isinstance(p, PropLit):
        return "True" if p.value else "False"
    if isinstance(p, PropVar):
        return p.name
    if isinstance(p, PredicateProp):
        args = [_oracle_expr(a, profile, uses_real, real_param) for a in p.args]
        if p.pred == "subset":
            return f"({args[0]} ⊆ {args[1]})"
        if p.pred == "congr_mod":
            return f"({args[0]} ≡ {args[1]} [ZMOD {args[2]}])"
        if p.pred == "continuous":
            return f"(Continuous {args[0]})"
        if p.pred == "tendsto_at_top":
            return f"(Filter.Tendsto {args[0]} Filter.atTop (nhds {args[1]}))"
        if p.pred == "is_symmetric":
            return f"(LinearMap.IsSymmetric {args[0]})"
        if p.pred == "mem":
            return f"({args[0]} ∈ {args[1]})"
        if p.pred == "pos_semidef":
            return f"(Matrix.PosSemidef {args[0]})"
        return f"({p.pred} {' '.join(args)})"
    if isinstance(p, Compare):
        # Deliberately keep source orientation (`≥`, `>`) directly without normalizing!
        sym = {"eq": "=", "ne": "≠", "lt": "<", "le": "≤", "gt": ">", "ge": "≥"}[p.op]
        l = _oracle_expr(p.left, profile, uses_real, real_param)
        r = _oracle_expr(p.right, profile, uses_real, real_param)
        if not is_ml:
            if isinstance(p.left, IntLit) and p.left.value == 0:
                if uses_real:
                    l = f"(0 : {real_param})"
                elif any(t == RAT for t in env.values()):
                    l = "(0 : Rat)"
                elif any(t == INT for t in env.values()):
                    l = "(0 : Int)"
            elif isinstance(p.right, IntLit) and p.right.value == 0:
                if uses_real:
                    r = f"(0 : {real_param})"
                elif any(t == RAT for t in env.values()):
                    r = "(0 : Rat)"
                elif any(t == INT for t in env.values()):
                    r = "(0 : Int)"
        return f"({l} {sym} {r})"
    if isinstance(p, InSet):
        el = _oracle_expr(p.element, profile, uses_real, real_param)
        se = _oracle_expr(p.set_expr, profile, uses_real, real_param)
        return f"({el} ∈ {se})" if is_ml else f"({se} {el})"
    if isinstance(p, NotProp):
        return f"(¬ {_oracle_prop(p.operand, profile, uses_real, env, real_param)})"
    if isinstance(p, LogicOp):
        sym = {"and": "∧", "or": "∨", "implies": "→", "iff": "↔"}[p.op]
        l = _oracle_prop(p.left, profile, uses_real, env, real_param)
        r = _oracle_prop(p.right, profile, uses_real, env, real_param)
        return f"({l} {sym} {r})"
    if isinstance(p, Quantifier):
        q = "∀" if p.quant == "forall" else "∃"
        inner = dict(env)
        inner[p.var] = p.var_type
        t_s = _oracle_type(p.var_type, profile, real_param)
        b_s = _oracle_prop(p.body, profile, uses_real, inner, real_param)
        return f"({q} ({p.var} : {t_s}), {b_s})"
    raise ValueError(f"Oracle cannot render {p!r}")


def render_independent_source_statement(
    src_ast: TheoremAST,
    profile: str,
    uses_real: bool,
    real_param: str = "R",
) -> str:
    """Independently render the full closed Lean proposition of `src_ast`."""
    env = {b.name: b.ty for b in src_ast.binders}
    prop = src_ast.to_statement_prop()
    return _oracle_prop(prop, profile, uses_real, env, real_param)
