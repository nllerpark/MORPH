"""Unified Mathematical AST shared by Python, TeX, and Discourse frontends."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
import re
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
class LeanExprSyntaxNode:
    """Structured Lean syntax for a term outside MORPH's semantic fragment.

    This retains constant identity, universe arguments, all application
    arguments, local identities, and binder structure. It is syntax only; the
    semantic hazard remains attached until Lean verifies an exact statement.
    """

    kind: str
    name: str = ""
    local_id: str = ""
    value: int = 0
    levels: tuple[str, ...] = ()
    children: tuple[LeanExprSyntaxNode, ...] = ()
    binder_info: str = "default"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "name": self.name,
            "local_id": self.local_id,
            "value": self.value,
            "levels": list(self.levels),
            "children": [child.to_dict() for child in self.children],
            "binder_info": self.binder_info,
        }

    @classmethod
    def from_dict(cls, value: Any) -> LeanExprSyntaxNode:
        """Decode the serialized Lean syntax subset, rejecting malformed nodes.

        This is deliberately a syntax integrity check, not a type checker:
        Lean's elaborator/kernel remain authoritative for types and defeq.
        """
        if not isinstance(value, dict):
            raise ValueError("Lean syntax node must be an object")
        required = {"kind", "name", "local_id", "value", "levels", "children", "binder_info"}
        if set(value) != required:
            raise ValueError("Lean syntax node has missing or unknown fields")
        kind, name, local_id = value["kind"], value["name"], value["local_id"]
        levels, children = value["levels"], value["children"]
        binder_info = value["binder_info"]
        if not isinstance(kind, str) or not isinstance(name, str) or not isinstance(local_id, str):
            raise ValueError("Lean syntax names and kind must be strings")
        if type(value["value"]) is not int or not isinstance(levels, list) or not all(
            isinstance(level, str) for level in levels
        ):
            raise ValueError("Lean syntax value or universe levels are malformed")
        if not isinstance(children, list) or not isinstance(binder_info, str):
            raise ValueError("Lean syntax children or binder info are malformed")
        node = cls(
            kind=kind,
            name=name,
            local_id=local_id,
            value=value["value"],
            levels=tuple(levels),
            children=tuple(cls.from_dict(child) for child in children),
            binder_info=binder_info,
        )
        node.validate_shape(recursive=False)
        return node

    def validate_shape(self, *, recursive: bool = True) -> None:
        """Check constructor arities and binder metadata before re-emission."""
        arities = {"local": 0, "const": 0, "nat": 0, "sort": 0, "app": -1,
                   "proj": 1, "lam": 2, "forall": 2, "let": 3}
        if self.kind not in arities:
            raise ValueError(f"unsupported serialized Lean syntax kind `{self.kind}`")
        arity = arities[self.kind]
        if (arity >= 0 and len(self.children) != arity) or (arity == -1 and len(self.children) < 2):
            raise ValueError(f"malformed child count for Lean syntax `{self.kind}`")
        if self.kind == "local" and (not self.local_id or self.name or self.levels):
            raise ValueError("malformed Lean local identity")
        if self.kind == "const" and (not self.name or self.local_id or self.children):
            raise ValueError("malformed Lean constant")
        if self.kind == "nat" and (self.value < 0 or self.name or self.local_id or self.children):
            raise ValueError("malformed natural literal")
        if self.kind == "sort" and (len(self.levels) != 1 or self.children):
            raise ValueError("malformed Lean sort")
        if self.kind in ("lam", "forall") and self.binder_info not in (
            "default", "implicit", "strictImplicit", "instImplicit"
        ):
            raise ValueError("unsupported Lean binder information")
        if self.kind in ("lam", "forall", "let") and not self.name:
            raise ValueError("Lean binder has no emitted name")
        if self.kind in ("lam", "forall", "let"):
            if self.name == "_" or not re.fullmatch(r"(?:[^\W\d]|_)[\w']*", self.name):
                raise ValueError("invalid Lean binder name")
        if self.kind in ("const", "proj") and not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", self.name):
            raise ValueError("invalid Lean constant or projection identity")
        if self.kind == "proj" and self.value < 0:
            raise ValueError("negative Lean projection index")
        if any(not re.fullmatch(r"[A-Za-z_0-9'()+ ]+", level) for level in self.levels):
            raise ValueError("invalid Lean universe expression")
        if recursive:
            for child in self.children:
                child.validate_shape()


@dataclass(frozen=True)
class LeanExprSyntax(Expr):
    """Faithful structured syntax whose semantics are outside MORPH's model."""

    node: LeanExprSyntaxNode
    local_dependencies: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LeanExprSyntax",
            "node": self.node.to_dict(),
            "local_dependencies": list(self.local_dependencies),
        }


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
class TypedMapApplicationExpr(Expr):
    """Application of a Lean map value with its exact coercion evidence.

    `function` is the complete elaborated coercion subtree, including the
    `DFunLike` map, domain, possibly dependent codomain, dictionary, map value,
    and universe levels. `argument` is preserved separately. The node models
    application syntax only; it does not interpret map laws or certify the
    Python-to-Lean semantic relation.
    """

    map_kind: str
    function: LeanExprSyntaxNode
    argument: LeanExprSyntaxNode
    local_dependencies: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "TypedMapApplicationExpr",
            "map_kind": self.map_kind,
            "function": self.function.to_dict(),
            "argument": self.argument.to_dict(),
            "local_dependencies": list(self.local_dependencies),
        }


@dataclass(frozen=True)
class IdealSpanExpr(Expr):
    """Typed `Ideal.span` term with its exact semiring evidence and set."""

    ring_type: LeanExprSyntaxNode
    semiring_evidence: LeanExprSyntaxNode
    generators: LeanExprSyntaxNode
    local_dependencies: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "IdealSpanExpr",
            "ring_type": self.ring_type.to_dict(),
            "semiring_evidence": self.semiring_evidence.to_dict(),
            "generators": self.generators.to_dict(),
            "local_dependencies": list(self.local_dependencies),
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


@dataclass(frozen=True)
class NatCardExpr(Expr):
    """Typed cardinality `Nat.card α` of a finite type `α` (e.g. `Fin n`, `ZMod n`)."""

    arg_type: MathType

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "NatCardExpr", "arg": self.arg_type.render_ir()}


@dataclass(frozen=True)
class FintypeCardExpr(Expr):
    """Typed cardinality `Fintype.card α`, guarded by its telescope instance."""

    arg_type: MathType
    instance_binder: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "FintypeCardExpr",
            "arg": self.arg_type.render_ir(),
            "instance_binder": self.instance_binder,
        }


@dataclass(frozen=True)
class TensorProductTmulExpr(Expr):
    """Exact typed application of `TensorProduct.tmul`.

    Each Lean term is reified from the elaborated expression, retaining the
    scalar, all class dictionaries, both module types, values, and the local
    telescope variables used by dependent arguments.
    """

    scalar_type: str
    scalar_ring_evidence: str
    left_type: str
    right_type: str
    left_add_monoid_evidence: str
    right_add_monoid_evidence: str
    left_module_evidence: str
    right_module_evidence: str
    left_value: str
    right_value: str
    local_dependencies: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "TensorProductTmulExpr",
            "scalar_type": self.scalar_type,
            "scalar_ring_evidence": self.scalar_ring_evidence,
            "left_type": self.left_type,
            "right_type": self.right_type,
            "left_add_monoid_evidence": self.left_add_monoid_evidence,
            "right_add_monoid_evidence": self.right_add_monoid_evidence,
            "left_module_evidence": self.left_module_evidence,
            "right_module_evidence": self.right_module_evidence,
            "left_value": self.left_value,
            "right_value": self.right_value,
            "local_dependencies": list(self.local_dependencies),
        }


@dataclass(frozen=True)
class LinearMapRTensorExpr(Expr):
    """Typed `LinearMap.rTensor` application with every implicit argument kept.

    The term nodes retain exact local/dictionary identities. This is a typed
    syntax constructor, not a claim that MORPH's semantic model interprets
    arbitrary module structures.
    """

    scalar_type: LeanExprSyntaxNode
    scalar_semiring_evidence: LeanExprSyntaxNode
    factor_type: LeanExprSyntaxNode
    source_type: LeanExprSyntaxNode
    target_type: LeanExprSyntaxNode
    factor_add_comm_monoid_evidence: LeanExprSyntaxNode
    source_add_comm_monoid_evidence: LeanExprSyntaxNode
    target_add_comm_monoid_evidence: LeanExprSyntaxNode
    factor_module_evidence: LeanExprSyntaxNode
    source_module_evidence: LeanExprSyntaxNode
    target_module_evidence: LeanExprSyntaxNode
    linear_map: LeanExprSyntaxNode
    application_argument: LeanExprSyntaxNode | None = None
    universe_levels: tuple[str, ...] = ()
    local_dependencies: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LinearMapRTensorExpr",
            "arguments": [
                self.scalar_type.to_dict(), self.scalar_semiring_evidence.to_dict(),
                self.factor_type.to_dict(), self.source_type.to_dict(),
                self.target_type.to_dict(), self.factor_add_comm_monoid_evidence.to_dict(),
                self.source_add_comm_monoid_evidence.to_dict(),
                self.target_add_comm_monoid_evidence.to_dict(),
                self.factor_module_evidence.to_dict(), self.source_module_evidence.to_dict(),
                self.target_module_evidence.to_dict(), self.linear_map.to_dict(),
            ],
            "universe_levels": list(self.universe_levels),
            "application_argument": (
                self.application_argument.to_dict() if self.application_argument is not None else None
            ),
            "local_dependencies": list(self.local_dependencies),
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
class LeanPropSyntax(PropExpr):
    """Exact structured proposition syntax outside MORPH's semantic model."""

    node: LeanExprSyntaxNode
    local_dependencies: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LeanPropSyntax",
            "node": self.node.to_dict(),
            "local_dependencies": list(self.local_dependencies),
        }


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
    binder_info: str = "default"

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "ty": self.ty.to_dict(), "binder_info": self.binder_info}


@dataclass(frozen=True)
class Assumption:
    name: str
    prop: PropExpr
    span: SourceSpan | None = field(default=None, compare=False)
    binder_info: str = "default"

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "prop": self.prop.to_dict(), "binder_info": self.binder_info}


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
    if isinstance(e, NatCardExpr):
        return f"Nat.card({e.arg_type.render_ir()})"
    if isinstance(e, FintypeCardExpr):
        return f"Fintype.card({e.arg_type.render_ir()})"
    if isinstance(e, TensorProductTmulExpr):
        return f"TensorProduct.tmul({e.left_value}, {e.right_value})"
    if isinstance(e, LinearMapRTensorExpr):
        rendered = "LinearMap.rTensor(" + format_lean_expr_syntax(e.linear_map) + ")"
        if e.application_argument is not None:
            rendered += f"({format_lean_expr_syntax(e.application_argument)})"
        return rendered
    if isinstance(e, TypedMapApplicationExpr):
        return f"{e.map_kind}.apply({format_lean_expr_syntax(e.function)}, {format_lean_expr_syntax(e.argument)})"
    if isinstance(e, IdealSpanExpr):
        return f"Ideal.span({format_lean_expr_syntax(e.generators)})"
    if isinstance(e, LeanExprSyntax):
        return f"LeanExprSyntax({format_lean_expr_syntax(e.node)})"
    return repr(e)


def format_lean_expr_syntax(node: LeanExprSyntaxNode) -> str:
    if node.kind == "const":
        levels = ".{" + ",".join(node.levels) + "}" if node.levels else ""
        return f"{node.name}{levels}"
    if node.kind == "local":
        return node.local_id
    if node.kind == "nat":
        return str(node.value)
    if node.kind == "sort":
        return f"Sort({node.levels[0] if node.levels else '?'})"
    if node.kind == "app":
        return "(" + " ".join(format_lean_expr_syntax(child) for child in node.children) + ")"
    if node.kind == "proj":
        return f"{node.name}.proj_{node.value}({format_lean_expr_syntax(node.children[0])})"
    if node.kind in ("lam", "forall"):
        return f"{node.kind} {node.name}, {format_lean_expr_syntax(node.children[1])}"
    if node.kind == "let":
        return f"let {node.name} := {format_lean_expr_syntax(node.children[1])}; {format_lean_expr_syntax(node.children[2])}"
    return f"unsupported({node.kind})"


def format_prop(p: PropExpr) -> str:
    if isinstance(p, LeanPropSyntax):
        return f"LeanPropSyntax({format_lean_expr_syntax(p.node)})"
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
    if isinstance(e, (LinearMapRTensorExpr, TypedMapApplicationExpr, IdealSpanExpr)):
        return e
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
    if isinstance(e, LeanExprSyntax):
        return LeanExprSyntax(
            _subst_lean_expr_syntax(e.node, mapping),
            local_dependencies=tuple(mapping.get(name, name) for name in e.local_dependencies),
            span=e.span,
        )
    if isinstance(e, LinearMapRTensorExpr):
        values = (
            e.scalar_type, e.scalar_semiring_evidence, e.factor_type,
            e.source_type, e.target_type, e.factor_add_comm_monoid_evidence,
            e.source_add_comm_monoid_evidence, e.target_add_comm_monoid_evidence,
            e.factor_module_evidence, e.source_module_evidence,
            e.target_module_evidence, e.linear_map,
        )
        application_argument = (
            _subst_lean_expr_syntax(e.application_argument, mapping)
            if e.application_argument is not None else None
        )
        return LinearMapRTensorExpr(
            *(_subst_lean_expr_syntax(value, mapping) for value in values),
            application_argument=application_argument,
            universe_levels=e.universe_levels,
            local_dependencies=tuple(mapping.get(name, name) for name in e.local_dependencies),
            span=e.span,
        )
    if isinstance(e, TypedMapApplicationExpr):
        return TypedMapApplicationExpr(
            e.map_kind,
            _subst_lean_expr_syntax(e.function, mapping),
            _subst_lean_expr_syntax(e.argument, mapping),
            local_dependencies=tuple(mapping.get(name, name) for name in e.local_dependencies),
            span=e.span,
        )
    if isinstance(e, IdealSpanExpr):
        return IdealSpanExpr(
            _subst_lean_expr_syntax(e.ring_type, mapping),
            _subst_lean_expr_syntax(e.semiring_evidence, mapping),
            _subst_lean_expr_syntax(e.generators, mapping),
            local_dependencies=tuple(mapping.get(name, name) for name in e.local_dependencies),
            span=e.span,
        )
    return e


def _subst_lean_expr_syntax(
    node: LeanExprSyntaxNode, mapping: dict[str, str]
) -> LeanExprSyntaxNode:
    if not mapping:
        return node
    used = set(mapping) | set(mapping.values())
    pending = [node]
    while pending:
        current = pending.pop()
        used.update((current.name, current.local_id))
        pending.extend(current.children)

    def visit(current: LeanExprSyntaxNode, scope: dict[str, str]) -> LeanExprSyntaxNode:
        if current.kind == "local":
            return replace(current, local_id=scope.get(current.local_id, current.local_id))
        if current.kind not in ("lam", "forall", "let"):
            return replace(current, children=tuple(visit(child, scope) for child in current.children))
        name = current.name
        inner = dict(scope)
        inner.pop(name, None)
        if name in inner.values():
            index = 1
            while f"{name}_{index}" in used:
                index += 1
            fresh = f"{name}_{index}"
            used.add(fresh)
            inner[name] = fresh
            name = fresh
        prefix = tuple(visit(child, scope) for child in current.children[:-1])
        return replace(current, name=name, children=(*prefix, visit(current.children[-1], inner)))

    return visit(node, mapping)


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
    if isinstance(p, LeanPropSyntax):
        return LeanPropSyntax(
            _subst_lean_expr_syntax(p.node, mapping),
            local_dependencies=tuple(mapping.get(name, name) for name in p.local_dependencies),
        )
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
