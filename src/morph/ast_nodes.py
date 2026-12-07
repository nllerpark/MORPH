"""Unified Mathematical AST shared by Python, TeX, and Discourse frontends."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from .diagnostics import SourceSpan
from .types import MathType, PROP, UnknownType


# ---------------------------------------------------------------------------
# Mathematical Expressions (Terms)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Expr:
    span: SourceSpan | None = field(default=None, kw_only=True, compare=False)

    def to_dict(self) -> dict[str, Any]:
        raise NotImplementedError


@dataclass(frozen=True)
class IntLit(Expr):
    value: int

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "IntLit", "value": self.value}


@dataclass(frozen=True)
class RatLit(Expr):
    num: int
    den: int

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "RatLit", "num": self.num, "den": self.den}


@dataclass(frozen=True)
class BoolLit(Expr):
    value: bool

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "BoolLit", "value": self.value}


@dataclass(frozen=True)
class Var(Expr):
    name: str
    ty: MathType | None = field(default=None, compare=False)

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "Var", "name": self.name}


@dataclass(frozen=True)
class UnaryOp(Expr):
    op: str  # "neg"
    operand: Expr

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "UnaryOp", "op": self.op, "operand": self.operand.to_dict()}


@dataclass(frozen=True)
class BinOp(Expr):
    op: str  # "add" | "sub" | "mul" | "div" | "pow"
    left: Expr
    right: Expr

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "BinOp",
            "op": self.op,
            "left": self.left.to_dict(),
            "right": self.right.to_dict(),
        }


@dataclass(frozen=True)
class CallExpr(Expr):
    func: str
    args: tuple[Expr, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "CallExpr",
            "func": self.func,
            "args": [a.to_dict() for a in self.args],
        }


@dataclass(frozen=True)
class LambdaExpr(Expr):
    """Higher-order mathematical function abstraction `lambda x: body`."""

    var: str
    body: Expr
    var_type: MathType | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LambdaExpr",
            "var": self.var,
            "body": self.body.to_dict(),
        }


@dataclass(frozen=True)
class FinSumExpr(Expr):
    """Finite sum `sum_{var = lower}^{upper} body` (or range `[0, upper)` when `exclusive_upper=True`)."""

    var: str
    lower: Expr
    upper: Expr
    body: Expr
    exclusive_upper: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "FinSumExpr",
            "var": self.var,
            "lower": self.lower.to_dict(),
            "upper": self.upper.to_dict(),
            "body": self.body.to_dict(),
            "exclusive_upper": self.exclusive_upper,
        }


# ---------------------------------------------------------------------------
# Mathematical Propositions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PropExpr:
    span: SourceSpan | None = field(default=None, kw_only=True, compare=False)

    def to_dict(self) -> dict[str, Any]:
        raise NotImplementedError


@dataclass(frozen=True)
class PropLit(PropExpr):
    value: bool  # True | False

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "PropLit", "value": self.value}


@dataclass(frozen=True)
class PropVar(PropExpr):
    name: str

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "PropVar", "name": self.name}


@dataclass(frozen=True)
class Compare(PropExpr):
    op: str  # "eq" | "ne" | "lt" | "le" | "gt" | "ge"
    left: Expr
    right: Expr

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "Compare",
            "op": self.op,
            "left": self.left.to_dict(),
            "right": self.right.to_dict(),
        }


@dataclass(frozen=True)
class InSet(PropExpr):
    element: Expr
    set_expr: Expr

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "InSet",
            "element": self.element.to_dict(),
            "set_expr": self.set_expr.to_dict(),
        }


@dataclass(frozen=True)
class PredicateProp(PropExpr):
    """Structured mathematical predicate (e.g., `subset(A, B)`, `continuous(f)`, `congr_mod(a, b, n)`, `is_symmetric(T)`, `tendsto_at_top(f, L)`)."""

    pred: str
    args: tuple[Expr, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "PredicateProp",
            "pred": self.pred,
            "args": [a.to_dict() for a in self.args],
        }


@dataclass(frozen=True)
class NotProp(PropExpr):
    operand: PropExpr

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "NotProp", "operand": self.operand.to_dict()}


@dataclass(frozen=True)
class LogicOp(PropExpr):
    op: str  # "and" | "or" | "implies" | "iff"
    left: PropExpr
    right: PropExpr

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LogicOp",
            "op": self.op,
            "left": self.left.to_dict(),
            "right": self.right.to_dict(),
        }


@dataclass(frozen=True)
class Quantifier(PropExpr):
    quant: str  # "forall" | "exists"
    var: str
    var_type: MathType
    body: PropExpr

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "Quantifier",
            "quant": self.quant,
            "var": self.var,
            "var_type": self.var_type.to_dict(),
            "body": self.body.to_dict(),
        }


# ---------------------------------------------------------------------------
# Proof & Theorem AST
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Binder:
    name: str
    ty: MathType
    span: SourceSpan | None = field(default=None, compare=False)

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "ty": self.ty.to_dict()}


@dataclass(frozen=True)
class Assumption:
    name: str
    prop: PropExpr
    span: SourceSpan | None = field(default=None, compare=False)

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "prop": self.prop.to_dict()}


@dataclass(frozen=True)
class ProofStepAST:
    span: SourceSpan | None = field(default=None, kw_only=True, compare=False)


@dataclass(frozen=True)
class LetStepAST(ProofStepAST):
    name: str
    expr: Expr
    ty: MathType | None = None


@dataclass(frozen=True)
class AssumeStepAST(ProofStepAST):
    name: str
    prop: PropExpr


@dataclass(frozen=True)
class HaveStepAST(ProofStepAST):
    name: str
    prop: PropExpr
    justification: str = "auto"  # "auto" | "ring" | "omega" | "linarith" | "nlinarith" | "positivity" | "field_simp" | "decide" | "simp" | "exact" | "theorem" | "witness"
    deps: tuple[str, ...] = ()
    theorem_name: str | None = None
    theorem_args: tuple[Expr, ...] = ()
    witness: Expr | None = None


@dataclass(frozen=True)
class CaseSplitStepAST(ProofStepAST):
    condition: PropExpr
    pos_name: str
    neg_name: str
    then_steps: tuple[ProofStepAST, ...]
    else_steps: tuple[ProofStepAST, ...]
    goal: PropExpr | None = None
    result_name: str | None = None


@dataclass(frozen=True)
class InductionStepAST(ProofStepAST):
    var: str
    ind_var: str
    ih_name: str
    base_steps: tuple[ProofStepAST, ...]
    step_steps: tuple[ProofStepAST, ...]
    goal: PropExpr | None = None
    result_name: str | None = None


@dataclass(frozen=True)
class ContradictionStepAST(ProofStepAST):
    deps: tuple[str, ...] = ()
    goal: PropExpr | None = None


@dataclass(frozen=True)
class CertifyStepAST(ProofStepAST):
    name: str
    prop: PropExpr


@dataclass(frozen=True)
class TheoremAST:
    """A mathematical theorem statement with an optional proof body."""

    name: str
    binders: tuple[Binder, ...]
    assumptions: tuple[Assumption, ...]
    conclusion: PropExpr
    steps: tuple[ProofStepAST, ...] = ()
    frontend: str = "unknown"
    source_text: str = ""
    span: SourceSpan | None = field(default=None, compare=False)

    def to_statement_prop(self) -> PropExpr:
        """Fold binders and assumptions into a single closed proposition."""
        body: PropExpr = self.conclusion
        for a in reversed(self.assumptions):
            body = LogicOp("implies", a.prop, body)
        for b in reversed(self.binders):
            body = Quantifier("forall", b.name, b.ty, body)
        return body

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "frontend": self.frontend,
            "binders": [b.to_dict() for b in self.binders],
            "assumptions": [a.to_dict() for a in self.assumptions],
            "conclusion": self.conclusion.to_dict(),
            "step_count": len(self.steps),
        }


# ---------------------------------------------------------------------------
# Pretty Printing & Canonical Normalization
# ---------------------------------------------------------------------------


def format_expr(e: Expr) -> str:
    if isinstance(e, IntLit):
        return str(e.value)
    if isinstance(e, RatLit):
        return f"({e.num}/{e.den})" if e.den != 1 else str(e.num)
    if isinstance(e, BoolLit):
        return "true" if e.value else "false"
    if isinstance(e, Var):
        return e.name
    if isinstance(e, UnaryOp):
        if e.op == "neg":
            return f"(-{format_expr(e.operand)})"
        return f"{e.op}({format_expr(e.operand)})"
    if isinstance(e, BinOp):
        op_sym = {"add": "+", "sub": "-", "mul": "*", "div": "/", "pow": "^"}.get(
            e.op, e.op
        )
        return f"({format_expr(e.left)} {op_sym} {format_expr(e.right)})"
    if isinstance(e, CallExpr):
        args_s = ", ".join(format_expr(a) for a in e.args)
        return f"{e.func}({args_s})"
    if isinstance(e, LambdaExpr):
        return f"(fun {e.var} => {format_expr(e.body)})"
    if isinstance(e, FinSumExpr):
        rng = "..<" if e.exclusive_upper else ".."
        return f"sum({e.var}={format_expr(e.lower)}{rng}{format_expr(e.upper)}, {format_expr(e.body)})"
    return repr(e)


def format_prop(p: PropExpr) -> str:
    if isinstance(p, PropLit):
        return "True" if p.value else "False"
    if isinstance(p, PropVar):
        return p.name
    if isinstance(p, Compare):
        sym = {
            "eq": "=",
            "ne": "!=",
            "lt": "<",
            "le": "<=",
            "gt": ">",
            "ge": ">=",
        }[p.op]
        return f"{format_expr(p.left)} {sym} {format_expr(p.right)}"
    if isinstance(p, InSet):
        return f"{format_expr(p.element)} in {format_expr(p.set_expr)}"
    if isinstance(p, PredicateProp):
        args_s = ", ".join(format_expr(a) for a in p.args)
        return f"{p.pred}({args_s})"
    if isinstance(p, NotProp):
        return f"not ({format_prop(p.operand)})"
    if isinstance(p, LogicOp):
        sym = {"and": "and", "or": "or", "implies": "=>", "iff": "<=>"}[p.op]
        return f"({format_prop(p.left)} {sym} {format_prop(p.right)})"
    if isinstance(p, Quantifier):
        return f"{p.quant} {p.var} : {p.var_type.render_ir()}, {format_prop(p.body)}"
    return repr(p)


def normalize_expr(e: Expr) -> Expr:
    """Canonicalize an expression without altering mathematical meaning."""
    if isinstance(e, (IntLit, RatLit, BoolLit, Var)):
        return e
    if isinstance(e, UnaryOp):
        inner = normalize_expr(e.operand)
        if e.op == "neg" and isinstance(inner, IntLit):
            return IntLit(-inner.value, span=e.span)
        return UnaryOp(e.op, inner, span=e.span)
    if isinstance(e, BinOp):
        left = normalize_expr(e.left)
        right = normalize_expr(e.right)
        return BinOp(e.op, left, right, span=e.span)
    if isinstance(e, CallExpr):
        return CallExpr(
            e.func, tuple(normalize_expr(a) for a in e.args), span=e.span
        )
    if isinstance(e, LambdaExpr):
        return LambdaExpr(e.var, normalize_expr(e.body), var_type=e.var_type, span=e.span)
    if isinstance(e, FinSumExpr):
        return FinSumExpr(
            e.var,
            normalize_expr(e.lower),
            normalize_expr(e.upper),
            normalize_expr(e.body),
            exclusive_upper=e.exclusive_upper,
            span=e.span,
        )
    return e


def normalize_prop(p: PropExpr) -> PropExpr:
    """Canonicalize proposition form (e.g., `a >= b` -> `b <= a`, `a > b` -> `b < a`)."""
    if isinstance(p, (PropLit, PropVar)):
        return p
    if isinstance(p, Compare):
        l = normalize_expr(p.left)
        r = normalize_expr(p.right)
        if p.op == "ge":
            return Compare("le", r, l, span=p.span)
        if p.op == "gt":
            return Compare("lt", r, l, span=p.span)
        return Compare(p.op, l, r, span=p.span)
    if isinstance(p, InSet):
        return InSet(normalize_expr(p.element), normalize_expr(p.set_expr), span=p.span)
    if isinstance(p, PredicateProp):
        return PredicateProp(p.pred, tuple(normalize_expr(a) for a in p.args), span=p.span)
    if isinstance(p, NotProp):
        return NotProp(normalize_prop(p.operand), span=p.span)
    if isinstance(p, LogicOp):
        return LogicOp(
            p.op, normalize_prop(p.left), normalize_prop(p.right), span=p.span
        )
    if isinstance(p, Quantifier):
        return Quantifier(
            p.quant, p.var, p.var_type, normalize_prop(p.body), span=p.span
        )
    return p


def _subst_expr(e: Expr, mapping: dict[str, str]) -> Expr:
    if isinstance(e, Var):
        return Var(mapping.get(e.name, e.name), ty=e.ty, span=e.span)
    if isinstance(e, UnaryOp):
        return UnaryOp(e.op, _subst_expr(e.operand, mapping), span=e.span)
    if isinstance(e, BinOp):
        return BinOp(
            e.op,
            _subst_expr(e.left, mapping),
            _subst_expr(e.right, mapping),
            span=e.span,
        )
    if isinstance(e, CallExpr):
        return CallExpr(
            e.func,
            tuple(_subst_expr(a, mapping) for a in e.args),
            span=e.span,
        )
    if isinstance(e, LambdaExpr):
        inner_map = dict(mapping)
        inner_map.pop(e.var, None)
        return LambdaExpr(e.var, _subst_expr(e.body, inner_map), var_type=e.var_type, span=e.span)
    if isinstance(e, FinSumExpr):
        inner_map = dict(mapping)
        inner_map.pop(e.var, None)
        return FinSumExpr(
            e.var,
            _subst_expr(e.lower, mapping),
            _subst_expr(e.upper, mapping),
            _subst_expr(e.body, inner_map),
            exclusive_upper=e.exclusive_upper,
            span=e.span,
        )
    return e


def alpha_canonical_prop(
    p: PropExpr,
    mapping: dict[str, str] | None = None,
    counter: list[int] | None = None,
) -> PropExpr:
    """Alpha-normalize bound variable names into de Bruijn-style canonical names (`_v0`, `_v1`, ...)."""
    if mapping is None:
        mapping = {}
    if counter is None:
        counter = [0]
    p = normalize_prop(p)
    if isinstance(p, PropLit):
        return p
    if isinstance(p, PropVar):
        return PropVar(mapping.get(p.name, p.name))
    if isinstance(p, Compare):
        return Compare(
            p.op, _subst_expr(p.left, mapping), _subst_expr(p.right, mapping)
        )
    if isinstance(p, InSet):
        return InSet(_subst_expr(p.element, mapping), _subst_expr(p.set_expr, mapping))
    if isinstance(p, PredicateProp):
        return PredicateProp(p.pred, tuple(_subst_expr(a, mapping) for a in p.args))
    if isinstance(p, NotProp):
        return NotProp(alpha_canonical_prop(p.operand, mapping, counter))
    if isinstance(p, LogicOp):
        return LogicOp(
            p.op,
            alpha_canonical_prop(p.left, mapping, counter),
            alpha_canonical_prop(p.right, mapping, counter),
        )
    if isinstance(p, Quantifier):
        fresh = f"_v{counter[0]}"
        counter[0] += 1
        inner_map = dict(mapping)
        inner_map[p.var] = fresh
        return Quantifier(
            p.quant, fresh, p.var_type, alpha_canonical_prop(p.body, inner_map, counter)
        )
    return p


def prop_uses_real(p: PropExpr) -> bool:
    if isinstance(p, Quantifier):
        from .types import uses_real_type

        return uses_real_type(p.var_type) or prop_uses_real(p.body)
    if isinstance(p, LogicOp):
        return prop_uses_real(p.left) or prop_uses_real(p.right)
    if isinstance(p, NotProp):
        return prop_uses_real(p.operand)
    return False
