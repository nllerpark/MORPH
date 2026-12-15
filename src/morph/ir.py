"""Typed Proof IR with SSA-style immutable proof values and lexical scopes.

Design follows MLIR/LLVM principles:
- Every proof step defines an immutable SSA value (`%h1 : Proof[...]`)
- Lexical regions (`CaseSplitNode`, `InductionNode`) preserve block scoping and
  never flatten branch hypotheses into an unscoped DAG
- Explicit dependency lists enable dependency-preserving topological scheduling
- Unresolved metavariables and obligations are first-class IR entities
- Textual IR representation is directly aligned with a future `morph.*` MLIR dialect
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any

from .ast_nodes import (
    Expr,
    PropExpr,
    alpha_canonical_prop,
    format_expr,
    format_prop,
    normalize_expr,
    normalize_prop,
)
from .diagnostics import SourceSpan
from .types import MathType, uses_real_type


@dataclass(frozen=True)
class TypeclassConstraint:
    """First-class typeclass constraint in ProofIR (e.g. `InnerProductSpace Real E`)."""

    class_name: str
    args: tuple[str, ...]
    binder_name: str | None = None
    exact_type: str | None = None
    local_dependencies: tuple[str, ...] = ()

    def render_ir(self) -> str:
        return f"[{self.class_name} {' '.join(self.args)}]"

    def to_dict(self) -> dict[str, Any]:
        return {
            "class_name": self.class_name,
            "args": list(self.args),
            "binder_name": self.binder_name,
            "exact_type": self.exact_type,
            "local_dependencies": list(self.local_dependencies),
        }


@dataclass(frozen=True)
class MetaVar:
    """Scoped unresolved metavariable (type, witness, or proof term hole)."""

    id: str
    kind: str  # "type" | "witness" | "proof"
    expected: str
    scope_id: int = 0
    constraints: tuple[str, ...] = ()
    span: SourceSpan | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "kind": self.kind,
            "expected": self.expected,
            "scope_id": self.scope_id,
            "constraints": list(self.constraints),
            "span": self.span.to_dict() if self.span else None,
        }


@dataclass(frozen=True)
class ProofObligation:
    """Explicit unresolved proof obligation (e.g., `denominator != 0` or missing step)."""

    id: str
    prop: PropExpr
    reason: str
    ir_node_id: str | None = None
    span: SourceSpan | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "prop": format_prop(self.prop),
            "reason": self.reason,
            "ir_node_id": self.ir_node_id,
            "span": self.span.to_dict() if self.span else None,
        }


@dataclass
class IRNode:
    """Base class for a typed SSA proof IR node."""

    node_id: str
    scope_id: int
    deps: list[str] = field(default_factory=list)
    implicit_deps: list[str] = field(default_factory=list)
    metavar_deps: list[str] = field(default_factory=list)
    span: SourceSpan | None = None

    def to_dict(self) -> dict[str, Any]:
        raise NotImplementedError


@dataclass
class LetVarNode(IRNode):
    """Binds a local immutable mathematical value `%x : T = expr`."""

    var_name: str = ""
    ty: MathType | None = None
    expr: Expr | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.let",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "var_name": self.var_name,
            "ty": self.ty.render_ir() if self.ty else "?",
            "expr": format_expr(self.expr) if self.expr else "",
            "deps": list(self.deps),
        }


@dataclass
class AssumeNode(IRNode):
    """Introduces a local hypothesis `%h : Proof[P]`."""

    proof_name: str = ""
    prop: PropExpr | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.assume",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "proof_name": self.proof_name,
            "prop": format_prop(self.prop) if self.prop else "",
            "deps": list(self.deps),
        }


@dataclass
class HaveNode(IRNode):
    """Derives an immutable proof value `%h : Proof[P]` via an inference rule."""

    proof_name: str = ""
    prop: PropExpr | None = None
    rule: str = "auto"  # "auto" | "ring" | "omega" | "linarith" | "nlinarith" | "positivity" | "field_simp" | "decide" | "simp" | "exact" | "theorem" | "witness"
    theorem_ref: str | None = None
    theorem_args: list[Expr] = field(default_factory=list)
    witness: Expr | None = None
    goal_class: str = "general"  # classified by analysis pass for tactic selection

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.have",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "proof_name": self.proof_name,
            "prop": format_prop(self.prop) if self.prop else "",
            "rule": self.rule,
            "goal_class": self.goal_class,
            "theorem_ref": self.theorem_ref,
            "theorem_args": [format_expr(a) for a in self.theorem_args],
            "witness": format_expr(self.witness) if self.witness else None,
            "deps": list(self.deps),
        }


@dataclass
class CaseSplitNode(IRNode):
    """Scoped classical case split with two isolated child lexical regions."""

    condition: PropExpr | None = None
    pos_name: str = "h_pos"
    neg_name: str = "h_neg"
    then_scope_id: int = 0
    else_scope_id: int = 0
    then_nodes: list[IRNode] = field(default_factory=list)
    else_nodes: list[IRNode] = field(default_factory=list)
    goal: PropExpr | None = None
    proof_name: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.case_split",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "proof_name": self.proof_name,
            "condition": format_prop(self.condition) if self.condition else "",
            "pos_name": self.pos_name,
            "neg_name": self.neg_name,
            "then_scope_id": self.then_scope_id,
            "else_scope_id": self.else_scope_id,
            "then_nodes": [n.to_dict() for n in self.then_nodes],
            "else_nodes": [n.to_dict() for n in self.else_nodes],
            "goal": format_prop(self.goal) if self.goal else None,
            "deps": list(self.deps),
        }


@dataclass
class InductionNode(IRNode):
    """Scoped structural induction on a `Nat` variable with base & inductive regions."""

    target_var: str = ""
    ind_var: str = "k"
    ih_name: str = "ih"
    base_scope_id: int = 0
    step_scope_id: int = 0
    base_nodes: list[IRNode] = field(default_factory=list)
    step_nodes: list[IRNode] = field(default_factory=list)
    goal: PropExpr | None = None
    proof_name: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.induction",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "proof_name": self.proof_name,
            "target_var": self.target_var,
            "ind_var": self.ind_var,
            "ih_name": self.ih_name,
            "base_scope_id": self.base_scope_id,
            "step_scope_id": self.step_scope_id,
            "base_nodes": [n.to_dict() for n in self.base_nodes],
            "step_nodes": [n.to_dict() for n in self.step_nodes],
            "goal": format_prop(self.goal) if self.goal else None,
            "deps": list(self.deps),
        }


@dataclass
class ContradictionNode(IRNode):
    """Ex falso quodlibet / contradiction elimination from hypotheses."""

    goal: PropExpr | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.contradiction",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "goal": format_prop(self.goal) if self.goal else None,
            "deps": list(self.deps),
        }


@dataclass
class CertifyNode(IRNode):
    """Exact computational certificate checked by Lean's kernel (`decide` / `rfl`)."""

    proof_name: str = ""
    prop: PropExpr | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "op": "morph.certify",
            "node_id": self.node_id,
            "scope_id": self.scope_id,
            "proof_name": self.proof_name,
            "prop": format_prop(self.prop) if self.prop else "",
            "deps": list(self.deps),
        }


@dataclass
class TypedBinder:
    name: str
    ty: MathType
    span: SourceSpan | None = None
    binder_info: str = "default"

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "ty": self.ty.render_ir(), "binder_info": self.binder_info}


@dataclass
class TypedAssumption:
    name: str
    prop: PropExpr
    span: SourceSpan | None = None
    binder_info: str = "default"

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "prop": format_prop(self.prop), "binder_info": self.binder_info}


@dataclass
class ProofIR:
    """Top-level Typed Proof IR module for a single theorem."""

    theorem_name: str
    binders: list[TypedBinder]
    assumptions: list[TypedAssumption]
    conclusion: PropExpr
    nodes: list[IRNode] = field(default_factory=list)
    typeclass_constraints: list[TypeclassConstraint] = field(default_factory=list)
    metavars: list[MetaVar] = field(default_factory=list)
    obligations: list[ProofObligation] = field(default_factory=list)
    frontend: str = "unknown"
    uses_real: bool = False
    schedule_order: list[str] = field(default_factory=list)
    span: SourceSpan | None = None
    telescope_order: list[str] = field(default_factory=list)

    def compute_uses_real(self) -> bool:
        if any(uses_real_type(b.ty) for b in self.binders):
            self.uses_real = True
            return True
        from .ast_nodes import prop_uses_real

        if prop_uses_real(self.conclusion) or any(
            prop_uses_real(a.prop) for a in self.assumptions
        ):
            self.uses_real = True
            return True
        self.uses_real = False
        return False

    def closed_statement(self) -> PropExpr:
        from .ast_nodes import LogicOp, Quantifier

        body: PropExpr = self.conclusion
        for a in reversed(self.assumptions):
            body = LogicOp("implies", a.prop, body)
        for b in reversed(self.binders):
            body = Quantifier("forall", b.name, b.ty, body)
        return body

    def canonical_statement_hash(self) -> str:
        canon = alpha_canonical_prop(self.closed_statement())
        payload = json.dumps(canon.to_dict(), sort_keys=True)
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()

    def to_dict(self) -> dict[str, Any]:
        return {
            "dialect": "morph.v1",
            "theorem_name": self.theorem_name,
            "frontend": self.frontend,
            "uses_real": self.uses_real,
            "statement_hash": self.canonical_statement_hash(),
            "binders": [b.to_dict() for b in self.binders],
            "telescope_order": list(self.telescope_order),
            "assumptions": [a.to_dict() for a in self.assumptions],
            "conclusion": format_prop(self.conclusion),
            "nodes": [n.to_dict() for n in self.nodes],
            "typeclass_constraints": [tc.to_dict() for tc in self.typeclass_constraints],
            "schedule_order": list(self.schedule_order),
            "metavars": [m.to_dict() for m in self.metavars],
            "obligations": [o.to_dict() for o in self.obligations],
        }


def _normalize_node(node: IRNode) -> IRNode:
    if isinstance(node, LetVarNode):
        return LetVarNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            var_name=node.var_name,
            ty=node.ty,
            expr=normalize_expr(node.expr) if node.expr else None,
        )
    if isinstance(node, AssumeNode):
        return AssumeNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            proof_name=node.proof_name,
            prop=normalize_prop(node.prop) if node.prop else None,
        )
    if isinstance(node, HaveNode):
        return HaveNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            proof_name=node.proof_name,
            prop=normalize_prop(node.prop) if node.prop else None,
            rule=node.rule,
            theorem_ref=node.theorem_ref,
            theorem_args=[normalize_expr(a) for a in node.theorem_args],
            witness=normalize_expr(node.witness) if node.witness else None,
            goal_class=node.goal_class,
        )
    if isinstance(node, CaseSplitNode):
        return CaseSplitNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            condition=normalize_prop(node.condition) if node.condition else None,
            pos_name=node.pos_name,
            neg_name=node.neg_name,
            then_scope_id=node.then_scope_id,
            else_scope_id=node.else_scope_id,
            then_nodes=[_normalize_node(n) for n in node.then_nodes],
            else_nodes=[_normalize_node(n) for n in node.else_nodes],
            goal=normalize_prop(node.goal) if node.goal else None,
            proof_name=node.proof_name,
        )
    if isinstance(node, InductionNode):
        return InductionNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            target_var=node.target_var,
            ind_var=node.ind_var,
            ih_name=node.ih_name,
            base_scope_id=node.base_scope_id,
            step_scope_id=node.step_scope_id,
            base_nodes=[_normalize_node(n) for n in node.base_nodes],
            step_nodes=[_normalize_node(n) for n in node.step_nodes],
            goal=normalize_prop(node.goal) if node.goal else None,
            proof_name=node.proof_name,
        )
    if isinstance(node, ContradictionNode):
        return ContradictionNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            goal=normalize_prop(node.goal) if node.goal else None,
        )
    if isinstance(node, CertifyNode):
        return CertifyNode(
            node_id=node.node_id,
            scope_id=node.scope_id,
            deps=list(node.deps),
            span=node.span,
            proof_name=node.proof_name,
            prop=normalize_prop(node.prop) if node.prop else None,
        )
    return node


def normalize_ir(ir: ProofIR) -> ProofIR:
    """Return a canonical normalized ProofIR (frontend-independent form)."""
    norm = ProofIR(
        theorem_name=ir.theorem_name,
        binders=list(ir.binders),
        assumptions=[
            TypedAssumption(a.name, normalize_prop(a.prop), a.span)
            for a in ir.assumptions
        ],
        conclusion=normalize_prop(ir.conclusion),
        nodes=[_normalize_node(n) for n in ir.nodes],
        metavars=list(ir.metavars),
        obligations=list(ir.obligations),
        frontend=ir.frontend,
        schedule_order=list(ir.schedule_order),
        span=ir.span,
    )
    norm.compute_uses_real()
    return norm


def _print_nodes(nodes: list[IRNode], indent: int) -> list[str]:
    pad = "  " * indent
    lines: list[str] = []
    for node in nodes:
        dep_s = f" using [{', '.join('%' + d for d in node.deps)}]" if node.deps else ""
        if isinstance(node, LetVarNode):
            ty_s = node.ty.render_ir() if node.ty else "?"
            lines.append(
                f"{pad}%{node.var_name} : {ty_s} = morph.let {format_expr(node.expr)}"
            )
        elif isinstance(node, AssumeNode):
            lines.append(
                f"{pad}%{node.proof_name} : Proof[{format_prop(node.prop)}] = morph.assume"
            )
        elif isinstance(node, HaveNode):
            extra = ""
            if node.theorem_ref:
                args_s = ", ".join(format_expr(a) for a in node.theorem_args)
                extra = f" theorem @{node.theorem_ref}({args_s})"
            elif node.witness is not None:
                extra = f" witness {format_expr(node.witness)}"
            lines.append(
                f"{pad}%{node.proof_name} : Proof[{format_prop(node.prop)}] = morph.have<{node.rule}:{node.goal_class}>{extra}{dep_s}"
            )
        elif isinstance(node, CertifyNode):
            lines.append(
                f"{pad}%{node.proof_name} : Proof[{format_prop(node.prop)}] = morph.certify<exact>{dep_s}"
            )
        elif isinstance(node, ContradictionNode):
            goal_s = format_prop(node.goal) if node.goal else "False"
            lines.append(f"{pad}morph.contradiction : Proof[{goal_s}]{dep_s}")
        elif isinstance(node, CaseSplitNode):
            lines.append(
                f"{pad}%{node.proof_name} = morph.case_split ({format_prop(node.condition)}) {{"
            )
            lines.append(f"{pad}  ^pos(%{node.pos_name}):")
            lines.extend(_print_nodes(node.then_nodes, indent + 2))
            lines.append(f"{pad}  ^neg(%{node.neg_name}):")
            lines.extend(_print_nodes(node.else_nodes, indent + 2))
            lines.append(f"{pad}}}")
        elif isinstance(node, InductionNode):
            lines.append(
                f"{pad}%{node.proof_name} = morph.induction %{node.target_var} {{"
            )
            lines.append(f"{pad}  ^zero:")
            lines.extend(_print_nodes(node.base_nodes, indent + 2))
            lines.append(f"{pad}  ^succ(%{node.ind_var}, %{node.ih_name}):")
            lines.extend(_print_nodes(node.step_nodes, indent + 2))
            lines.append(f"{pad}}}")
    return lines


def print_ir(ir: ProofIR) -> str:
    """Render MLIR-inspired SSA textual Typed Proof IR."""
    binders_s = ", ".join(f"%{b.name} : {b.ty.render_ir()}" for b in ir.binders)
    assumes_s = ", ".join(
        f"%{a.name} : Proof[{format_prop(a.prop)}]" for a in ir.assumptions
    )
    sig_parts = [p for p in (binders_s, assumes_s) if p]
    header = f"morph.theorem @{ir.theorem_name}({', '.join(sig_parts)}) -> Proof[{format_prop(ir.conclusion)}] {{"
    lines = [header]
    lines.extend(_print_nodes(ir.nodes, indent=1))
    for ob in ir.obligations:
        lines.append(
            f"  !obligation %{ob.id} : Proof[{format_prop(ob.prop)}]  // {ob.reason}"
        )
    lines.append("}")
    return "\n".join(lines)
