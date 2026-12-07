"""Attribute Grammar & Semantic Constraint Propagation for MORPH Proof IR.

Implements the formal attribute tuple:

    Attr(v) = (type, context, proposition, dependencies, constraints, obligations)

Separates:
- Inherited attributes: lexical type environment, active hypotheses, scope ID, backend profile
- Synthesized attributes: inferred expression types, partial-operation domain constraints,
  matrix/operator/limit constraints, dependency sets, and explicit proof obligations.

Critically distinguishes partial mathematical operations (e.g., division `a / b` requiring
`b != 0` in mathematics, natural subtraction `a - b` requiring `b <= a`) from Lean's
totalized operations (`x / 0 = 0`, `3 - 5 = 0` in `Nat`), matching `MorphDiscourse.attr_div_sound`.
"""

from __future__ import annotations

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
    UnaryOp,
    Var,
    format_expr,
    format_prop,
    normalize_expr,
)
from ..diagnostics import Diagnostic, DiagnosticSeverity
from ..ir import (
    AssumeNode,
    CaseSplitNode,
    CertifyNode,
    ContradictionNode,
    HaveNode,
    IRNode,
    InductionNode,
    LetVarNode,
    ProofIR,
    ProofObligation,
)
from ..types import (
    BOOL,
    INT,
    Mat2Type,
    MatrixType,
    MathType,
    NAT,
    PROP,
    RAT,
    REAL,
    SetType,
    SubspaceType,
    UnknownType,
    common_numeric_type,
)


@dataclass
class NodeAttributes:
    """Synthesized and inherited attributes `Attr(v)` for one IR node."""

    node_id: str
    node_type: str
    context_vars: list[str] = field(default_factory=list)
    active_hyps: list[str] = field(default_factory=list)
    proposition: str | None = None
    dependencies: list[str] = field(default_factory=list)
    constraints: list[str] = field(default_factory=list)
    obligations: list[ProofObligation] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "node_id": self.node_id,
            "type": self.node_type,
            "context_vars": list(self.context_vars),
            "active_hyps": list(self.active_hyps),
            "proposition": self.proposition,
            "dependencies": list(self.dependencies),
            "constraints": list(self.constraints),
            "obligations": [o.to_dict() for o in self.obligations],
        }


@dataclass
class AttributeEvalResult:
    """Complete result of attribute grammar evaluation across a `ProofIR`."""

    ok: bool
    node_attributes: dict[str, NodeAttributes] = field(default_factory=dict)
    constraints: list[str] = field(default_factory=list)
    obligations: list[ProofObligation] = field(default_factory=list)
    diagnostics: list[Diagnostic] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "num_nodes": len(self.node_attributes),
            "constraints": list(self.constraints),
            "obligations": [o.to_dict() for o in self.obligations],
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }


def _is_known_nonzero(den: Expr, active_props: list[PropExpr]) -> bool:
    """Check whether denominator `den` is provably nonzero from literals or active hypotheses."""
    nd = normalize_expr(den)
    if isinstance(nd, IntLit):
        return nd.value != 0
    if isinstance(nd, RatLit):
        return nd.num != 0
    # Sum of strictly positive terms e.g. `x^2 + 1` or `1 + x^2`
    if isinstance(nd, BinOp) and nd.op == "add":
        if isinstance(nd.left, IntLit) and nd.left.value > 0 and _is_known_nonneg(nd.right, active_props):
            return True
        if isinstance(nd.right, IntLit) and nd.right.value > 0 and _is_known_nonneg(nd.left, active_props):
            return True
    # Check active hypotheses for `den != 0`, `den > 0`, `den < 0`, `0 < den`, `0 != den`
    for p in active_props:
        if isinstance(p, Compare):
            pl = normalize_expr(p.left)
            pr = normalize_expr(p.right)
            if p.op in ("ne", "gt", "lt") and pl == nd and pr == IntLit(0):
                return True
            if p.op in ("ne", "lt", "gt") and pr == nd and pl == IntLit(0):
                return True
            if p.op == "ge" and pl == nd and isinstance(pr, IntLit) and pr.value > 0:
                return True
            if p.op == "le" and pr == nd and isinstance(pl, IntLit) and pl.value > 0:
                return True
        elif isinstance(p, NotProp) and isinstance(p.operand, Compare) and p.operand.op == "eq":
            pl = normalize_expr(p.operand.left)
            pr = normalize_expr(p.operand.right)
            if (pl == nd and pr == IntLit(0)) or (pr == nd and pl == IntLit(0)):
                return True
    return False


def _is_known_nonneg(expr: Expr, active_props: list[PropExpr]) -> bool:
    ne = normalize_expr(expr)
    if isinstance(ne, IntLit):
        return ne.value >= 0
    if isinstance(ne, BinOp) and ne.op == "pow" and isinstance(ne.right, IntLit) and ne.right.value % 2 == 0:
        return True
    if isinstance(ne, BinOp) and ne.op == "mul" and ne.left == ne.right:
        return True
    for p in active_props:
        if isinstance(p, Compare):
            pl = normalize_expr(p.left)
            pr = normalize_expr(p.right)
            if p.op in ("ge", "gt") and pl == ne and pr == IntLit(0):
                return True
            if p.op in ("le", "lt") and pr == ne and pl == IntLit(0):
                return True
    return False


def _infer_expr_and_constraints(
    expr: Expr,
    env: dict[str, MathType],
    active_props: list[PropExpr],
    constraints: list[str],
    obligations: list[ProofObligation],
    diagnostics: list[Diagnostic],
    node_id: str,
    ob_counter: list[int],
    strict_division: bool = True,
) -> MathType:
    """Synthesize expression type while propagating domain & partial-operation constraints."""
    if isinstance(expr, IntLit):
        return INT
    if isinstance(expr, RatLit):
        if expr.den == 0:
            constraints.append("rat_literal_zero_denominator")
            diagnostics.append(
                Diagnostic(
                    code="ZERO_DENOMINATOR_LITERAL",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Rational literal `{expr.num}/{expr.den}` has zero denominator.",
                    ir_node_id=node_id,
                )
            )
        return RAT
    if isinstance(expr, BoolLit):
        return BOOL
    if isinstance(expr, Var):
        return env.get(expr.name, expr.ty or UnknownType())
    if isinstance(expr, UnaryOp):
        return _infer_expr_and_constraints(
            expr.operand, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
    if isinstance(expr, BinOp):
        lt = _infer_expr_and_constraints(
            expr.left, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        rt = _infer_expr_and_constraints(
            expr.right, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        if expr.op == "div":
            den_str = format_expr(expr.right)
            constraints.append(f"partial_div_nonzero({den_str} != 0)")
            if not _is_known_nonzero(expr.right, active_props):
                ob_counter[0] += 1
                ob = ProofObligation(
                    id=f"ob_div_{ob_counter[0]}",
                    prop=Compare("ne", expr.right, IntLit(0)),
                    reason=(
                        f"Mathematical division `{format_expr(expr)}` requires `{den_str} != 0` "
                        "(Lean totalizes `x / 0 = 0`, which is NOT mathematical division)."
                    ),
                    ir_node_id=node_id,
                    span=expr.span,
                )
                obligations.append(ob)
                if strict_division:
                    diagnostics.append(
                        Diagnostic(
                            code="DIVISION_NONZERO_OBLIGATION",
                            severity=DiagnosticSeverity.WARNING,
                            message=ob.reason,
                            span=expr.span,
                            ir_node_id=node_id,
                            repair_hint=f"Add hypothesis `{den_str} != 0` (or `{den_str} > 0`) before dividing.",
                        )
                    )
        if expr.op == "sub" and lt == NAT and rt == NAT:
            constraints.append(f"nat_sub_domain({format_expr(expr.right)} <= {format_expr(expr.left)})")
        if isinstance(lt, (Mat2Type, MatrixType)) or isinstance(rt, (Mat2Type, MatrixType)):
            constraints.append(f"matrix_dim_match({lt.render_ir()}, {expr.op})")
            if isinstance(lt, Mat2Type) and isinstance(rt, Mat2Type) and lt.elem != rt.elem:
                diagnostics.append(
                    Diagnostic(
                        code="MATRIX_ELEMENT_TYPE_MISMATCH",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Matrix element types `{lt.render_ir()}` and `{rt.render_ir()}` do not match.",
                        span=expr.span,
                        ir_node_id=node_id,
                    )
                )
            elif isinstance(lt, MatrixType) and isinstance(rt, MatrixType) and (lt.dim != rt.dim or lt.elem != rt.elem):
                diagnostics.append(
                    Diagnostic(
                        code="MATRIX_ELEMENT_TYPE_MISMATCH",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Matrix types `{lt.render_ir()}` and `{rt.render_ir()}` do not match.",
                        span=expr.span,
                        ir_node_id=node_id,
                    )
                )
            return lt if isinstance(lt, (Mat2Type, MatrixType)) else rt
        return common_numeric_type(lt, rt) or (lt if not isinstance(lt, UnknownType) else rt)

    if isinstance(expr, CallExpr):
        arg_types = [
            _infer_expr_and_constraints(
                a, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
            )
            for a in expr.args
        ]
        fn = expr.func
        if fn in ("det", "tr", "trace"):
            constraints.append(f"matrix_operator_domain({fn} : Matrix -> Scalar)")
            if len(arg_types) == 1 and not isinstance(arg_types[0], (Mat2Type, MatrixType, UnknownType)):
                diagnostics.append(
                    Diagnostic(
                        code="OPERATOR_DOMAIN_MISMATCH",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Operator `{fn}` expects a matrix (`Mat2` or `Matrix`), got `{arg_types[0].render_ir()}`.",
                        span=expr.span,
                        ir_node_id=node_id,
                    )
                )
            if arg_types and isinstance(arg_types[0], (Mat2Type, MatrixType)):
                return arg_types[0].elem
            return REAL
        if fn in ("transpose", "conjTranspose") and arg_types:
            return arg_types[0]
        if fn in ("norm", "inner"):
            constraints.append(f"hilbert_operator_domain({fn})")
            return REAL
        if fn in ("abs", "sqrt", "sin", "cos", "exp", "log"):
            if fn == "log" and expr.args:
                constraints.append(f"log_positive({format_expr(expr.args[0])} > 0)")
            if fn == "sqrt" and expr.args:
                constraints.append(f"sqrt_nonneg({format_expr(expr.args[0])} >= 0)")
            return REAL
        return UnknownType()

    if isinstance(expr, LambdaExpr):
        new_env = dict(env)
        new_env[expr.var] = expr.var_type or UnknownType()
        _infer_expr_and_constraints(
            expr.body, new_env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        return UnknownType()

    if isinstance(expr, FinSumExpr):
        _infer_expr_and_constraints(
            expr.lower, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        _infer_expr_and_constraints(
            expr.upper, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        new_env = dict(env)
        new_env[expr.var] = NAT
        return _infer_expr_and_constraints(
            expr.body, new_env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )

    return UnknownType()


def _check_prop_attributes(
    prop: PropExpr,
    env: dict[str, MathType],
    active_props: list[PropExpr],
    constraints: list[str],
    obligations: list[ProofObligation],
    diagnostics: list[Diagnostic],
    node_id: str,
    ob_counter: list[int],
    strict_division: bool = True,
) -> None:
    if isinstance(prop, (PropLit, PropVar)):
        return
    if isinstance(prop, Compare):
        _infer_expr_and_constraints(
            prop.left, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        _infer_expr_and_constraints(
            prop.right, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        return
    if isinstance(prop, InSet):
        _infer_expr_and_constraints(
            prop.element, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        st = _infer_expr_and_constraints(
            prop.set_expr, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        constraints.append(f"membership_domain({format_expr(prop.element)} in {format_expr(prop.set_expr)})")
        if not isinstance(st, (SetType, SubspaceType, UnknownType)):
            diagnostics.append(
                Diagnostic(
                    code="SET_MEMBERSHIP_DOMAIN_ERROR",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Right-hand side of membership `{format_prop(prop)}` has type `{st.render_ir()}`, not a Set/Subspace.",
                    span=prop.span,
                    ir_node_id=node_id,
                )
            )
        return
    if isinstance(prop, PredicateProp):
        for a in prop.args:
            _infer_expr_and_constraints(
                a, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
            )
        if prop.pred == "tendsto_at_top":
            constraints.append("limit_topology_domain(Filter.atTop, nhds)")
        elif prop.pred == "continuous":
            constraints.append("topological_space_domain(Continuous)")
        elif prop.pred == "is_symmetric":
            constraints.append("hilbert_symmetric_operator(LinearMap.IsSymmetric)")
        return
    if isinstance(prop, NotProp):
        _check_prop_attributes(
            prop.operand, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        return
    if isinstance(prop, LogicOp):
        _check_prop_attributes(
            prop.left, env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        # For `P -> Q`, `P` is an active hypothesis when checking `Q`!
        rhs_props = active_props + ([prop.left] if prop.op == "implies" else [])
        _check_prop_attributes(
            prop.right, env, rhs_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )
        return
    if isinstance(prop, Quantifier):
        new_env = dict(env)
        new_env[prop.var] = prop.var_type
        constraints.append(f"binder_domain({prop.var} : {prop.var_type.render_ir()})")
        _check_prop_attributes(
            prop.body, new_env, active_props, constraints, obligations, diagnostics, node_id, ob_counter, strict_division
        )


def evaluate_ir_attributes(ir: ProofIR, strict_division: bool = True) -> AttributeEvalResult:
    """Evaluate inherited & synthesized attributes across every node in `ProofIR`.

    Populates `Attr(v) = (type, context, proposition, dependencies, constraints, obligations)`
    without mutating or weakening the theorem statement.
    """
    env: dict[str, MathType] = {b.name: b.ty for b in ir.binders}
    active_props: list[PropExpr] = [a.prop for a in ir.assumptions]
    active_hyps: list[str] = [a.name for a in ir.assumptions]

    node_attrs: dict[str, NodeAttributes] = {}
    all_constraints: list[str] = []
    all_obligations: list[ProofObligation] = []
    diagnostics: list[Diagnostic] = []
    ob_counter = [0]

    # Evaluate theorem statement conclusion attributes
    stmt_constraints: list[str] = []
    stmt_obs: list[ProofObligation] = []
    _check_prop_attributes(
        ir.conclusion, env, active_props, stmt_constraints, stmt_obs, diagnostics, "%conclusion", ob_counter, strict_division
    )
    node_attrs["%conclusion"] = NodeAttributes(
        node_id="%conclusion",
        node_type=PROP.render_ir(),
        context_vars=list(env.keys()),
        active_hyps=list(active_hyps),
        proposition=format_prop(ir.conclusion),
        dependencies=[],
        constraints=stmt_constraints,
        obligations=stmt_obs,
    )
    all_constraints.extend(stmt_constraints)
    all_obligations.extend(stmt_obs)

    def walk(nodes: list[IRNode], local_env: dict[str, MathType], local_props: list[PropExpr], local_hyps: list[str]) -> None:
        cur_env = dict(local_env)
        cur_props = list(local_props)
        cur_hyps = list(local_hyps)

        for n in nodes:
            c_list: list[str] = []
            o_list: list[ProofObligation] = []
            nty = PROP.render_ir()
            prop_s: str | None = None

            if isinstance(n, LetVarNode):
                if n.expr is not None:
                    inferred = _infer_expr_and_constraints(
                        n.expr, cur_env, cur_props, c_list, o_list, diagnostics, n.node_id, ob_counter, strict_division
                    )
                    nty = (n.ty or inferred).render_ir()
                    cur_env[n.var_name] = n.ty or inferred
            elif isinstance(n, AssumeNode):
                if n.prop is not None:
                    _check_prop_attributes(
                        n.prop, cur_env, cur_props, c_list, o_list, diagnostics, n.node_id, ob_counter, strict_division
                    )
                    prop_s = format_prop(n.prop)
                    cur_props.append(n.prop)
                    cur_hyps.append(n.proof_name)
            elif isinstance(n, HaveNode):
                if n.prop is not None:
                    _check_prop_attributes(
                        n.prop, cur_env, cur_props, c_list, o_list, diagnostics, n.node_id, ob_counter, strict_division
                    )
                    prop_s = format_prop(n.prop)
                    cur_props.append(n.prop)
                    cur_hyps.append(n.proof_name)
                if n.theorem_ref:
                    c_list.append(f"theorem_applicability({n.theorem_ref}, arity={len(n.theorem_args)})")
            elif isinstance(n, CertifyNode):
                if n.prop is not None:
                    _check_prop_attributes(
                        n.prop, cur_env, cur_props, c_list, o_list, diagnostics, n.node_id, ob_counter, strict_division
                    )
                    prop_s = format_prop(n.prop)
                    cur_props.append(n.prop)
                    cur_hyps.append(n.proof_name)
            elif isinstance(n, CaseSplitNode):
                if n.condition is not None:
                    _check_prop_attributes(
                        n.condition, cur_env, cur_props, c_list, o_list, diagnostics, n.node_id, ob_counter, strict_division
                    )
                    prop_s = format_prop(n.condition)
                    walk(n.then_nodes, cur_env, cur_props + [n.condition], cur_hyps + [n.pos_name])
                    walk(n.else_nodes, cur_env, cur_props + [NotProp(n.condition)], cur_hyps + [n.neg_name])
                if n.goal is not None:
                    cur_props.append(n.goal)
                    cur_hyps.append(n.proof_name)
            elif isinstance(n, InductionNode):
                c_list.append(f"induction_nat_domain({n.target_var} : Nat)")
                walk(n.base_nodes, cur_env, cur_props, cur_hyps)
                step_env = dict(cur_env)
                step_env[n.ind_var] = NAT
                walk(n.step_nodes, step_env, cur_props, cur_hyps + [n.ih_name])
                if n.goal is not None:
                    cur_props.append(n.goal)
                    cur_hyps.append(n.proof_name)
            elif isinstance(n, ContradictionNode):
                if n.goal is not None:
                    prop_s = format_prop(n.goal)

            node_attrs[n.node_id] = NodeAttributes(
                node_id=n.node_id,
                node_type=nty,
                context_vars=list(cur_env.keys()),
                active_hyps=list(cur_hyps),
                proposition=prop_s,
                dependencies=list(n.deps),
                constraints=c_list,
                obligations=o_list,
            )
            all_constraints.extend(c_list)
            all_obligations.extend(o_list)

    walk(ir.nodes, env, active_props, active_hyps)

    has_err = any(d.severity == DiagnosticSeverity.ERROR for d in diagnostics)
    return AttributeEvalResult(
        ok=not has_err,
        node_attributes=node_attrs,
        constraints=all_constraints,
        obligations=all_obligations,
        diagnostics=diagnostics,
    )
