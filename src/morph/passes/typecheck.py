"""Bidirectional type checker, division-obligation detector, and goal classifier for ProofIR."""

from __future__ import annotations

from dataclasses import dataclass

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
)
from ..diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan
from ..ir import (
    AssumeNode,
    CaseSplitNode,
    CertifyNode,
    ContradictionNode,
    HaveNode,
    InductionNode,
    IRNode,
    LetVarNode,
    ProofIR,
    ProofObligation,
)
from ..types import (
    BOOL,
    COMPLEX,
    ENNREAL,
    INT,
    NAT,
    PROP,
    RAT,
    REAL,
    BoundedLinearMapType,
    FnType,
    GroupHomType,
    LinearMapType,
    Mat2Type,
    MathType,
    MatrixType,
    MeasureType,
    SetType,
    SpaceType,
    SubspaceType,
    ZModType,
    common_numeric_type,
    is_field,
    is_numeric,
    is_ordered_numeric,
)
from .theorem_registry import TheoremRegistry

TRANSCENDENTAL_FUNCS = frozenset({"sin", "cos", "exp", "ln", "sqrt"})


@dataclass
class TypeCheckResult:
    ok: bool
    diagnostics: list[Diagnostic]


class _IRTypeChecker:
    def __init__(self, ir: ProofIR, registry: TheoremRegistry) -> None:
        self.ir = ir
        self.registry = registry
        self.diagnostics: list[Diagnostic] = []
        self._ob_counter = 0

    def _err(
        self,
        code: str,
        message: str,
        span: SourceSpan | None = None,
        ir_node_id: str | None = None,
        hint: str | None = None,
    ) -> None:
        self.diagnostics.append(
            Diagnostic(
                code=code,
                severity=DiagnosticSeverity.ERROR,
                message=message,
                span=span,
                ir_node_id=ir_node_id,
                repair_hint=hint,
            )
        )

    def _add_obligation(
        self,
        prop: PropExpr,
        reason: str,
        ir_node_id: str | None,
        span: SourceSpan | None,
    ) -> None:
        self._ob_counter += 1
        ob_id = f"ob_{self._ob_counter}"
        self.ir.obligations.append(
            ProofObligation(
                id=ob_id,
                prop=prop,
                reason=reason,
                ir_node_id=ir_node_id,
                span=span,
            )
        )
        self.diagnostics.append(
            Diagnostic(
                code="MISSING_PROOF_OBLIGATION",
                severity=DiagnosticSeverity.OBLIGATION,
                message=f"Missing proof obligation: {format_prop(prop)} ({reason})",
                span=span,
                ir_node_id=ir_node_id,
                repair_hint=f"Add an explicit assumption `assume({format_prop(prop)})` or prove it before this step.",
            )
        )

    def run(self) -> TypeCheckResult:
        env: dict[str, MathType] = {}
        for b in self.ir.binders:
            if b.name in env:
                self._err("DUPLICATE_BINDER", f"Duplicate variable binder `{b.name}`.", b.span)
            env[b.name] = b.ty

        assumed_props: list[PropExpr] = []
        for a in self.ir.assumptions:
            self._check_prop(a.prop, env, assumed_props, ir_node_id=f"asm:{a.name}")
            assumed_props.append(a.prop)

        self._check_prop(self.ir.conclusion, env, assumed_props, ir_node_id="conclusion")

        self._check_nodes(self.ir.nodes, dict(env), list(assumed_props))
        self.ir.compute_uses_real()

        has_err = any(
            d.severity == DiagnosticSeverity.ERROR for d in self.diagnostics
        )
        return TypeCheckResult(ok=not has_err, diagnostics=self.diagnostics)

    def _has_nonzero_assumption(self, denom: Expr, assumed_props: list[PropExpr]) -> bool:
        if isinstance(denom, IntLit) and denom.value != 0:
            return True
        if isinstance(denom, RatLit) and denom.num != 0:
            return True
        zero = IntLit(0)
        for p in assumed_props:
            if isinstance(p, Compare):
                if p.op == "ne" and ((p.left == denom and p.right == zero) or (p.right == denom and p.left == zero)):
                    return True
                if p.op in {"lt", "gt"} and ((p.left == zero and p.right == denom) or (p.left == denom and p.right == zero)):
                    return True
            if isinstance(p, LogicOp) and p.op == "and":
                if self._has_nonzero_assumption(denom, [p.left, p.right]):
                    return True
        return False

    def _infer_expr(
        self,
        e: Expr,
        env: dict[str, MathType],
        assumed_props: list[PropExpr],
        ir_node_id: str | None = None,
        expected_numeric: MathType | None = None,
    ) -> MathType | None:
        if isinstance(e, IntLit):
            if expected_numeric is not None and is_numeric(expected_numeric):
                if e.value < 0 and expected_numeric == NAT:
                    self._err(
                        "INVALID_TYPE",
                        f"Negative integer literal `{e.value}` cannot have type `Nat`.",
                        e.span,
                        ir_node_id,
                    )
                    return None
                return expected_numeric
            return INT if e.value < 0 else NAT
        if isinstance(e, RatLit):
            return REAL if expected_numeric == REAL else RAT
        if isinstance(e, BoolLit):
            return BOOL
        if isinstance(e, Var):
            if e.name not in env:
                self._err(
                    "UNBOUND_VARIABLE",
                    f"Unbound variable `{e.name}` in current lexical scope.",
                    e.span,
                    ir_node_id,
                    hint=f"Declare `{e.name}` as a theorem parameter or local `let` binding.",
                )
                return None
            return env[e.name]
        if isinstance(e, UnaryOp):
            inner = self._infer_expr(e.operand, env, assumed_props, ir_node_id, expected_numeric)
            if inner is None:
                return None
            if inner == NAT:
                return INT
            if isinstance(inner, SpaceType) and inner.structure_kind in {
                "VectorSpace", "InnerProductSpace", "FiniteInnerSpace", "NormedSpace", "CommRing"
            }:
                return inner
            if not is_numeric(inner):
                self._err(
                    "TYPE_MISMATCH",
                    f"Unary negation requires a numeric/additive-group expression, received `{inner.render_ir()}`.",
                    e.span,
                    ir_node_id,
                )
                return None
            return inner
        if isinstance(e, BinOp):
            lt = self._infer_expr(e.left, env, assumed_props, ir_node_id, expected_numeric)
            rt = self._infer_expr(e.right, env, assumed_props, ir_node_id, expected_numeric)
            if lt is None or rt is None:
                return None

            # Matrix / VectorSpace / Group / Complex binary operations
            if isinstance(lt, Mat2Type) and isinstance(rt, Mat2Type):
                if e.op in {"add", "sub", "mul"}:
                    common = common_numeric_type(lt.elem, rt.elem)
                    if common is not None:
                        return Mat2Type(common)
                self._err(
                    "TYPE_MISMATCH",
                    f"Operator `{e.op}` is not supported between `{lt.render_ir()}` and `{rt.render_ir()}`.",
                    e.span,
                    ir_node_id,
                )
                return None

            if isinstance(lt, MatrixType) and isinstance(rt, MatrixType) and lt.dim == rt.dim:
                if e.op in {"add", "sub", "mul"}:
                    common = common_numeric_type(lt.elem, rt.elem)
                    if common is not None:
                        return MatrixType(lt.dim, common)

            if isinstance(lt, BoundedLinearMapType) and lt == rt and e.op in {"add", "sub"}:
                return lt

            if isinstance(lt, SpaceType) and lt == rt:
                if lt.structure_kind in {"VectorSpace", "InnerProductSpace", "FiniteInnerSpace", "NormedSpace"} and e.op in {"add", "sub"}:
                    return lt
                if lt.structure_kind == "Group" and e.op == "mul":
                    return lt
                if lt.structure_kind == "CommRing" and e.op in {"add", "sub", "mul"}:
                    return lt

            if isinstance(lt, SpaceType) and lt.structure_kind == "Group" and e.op == "pow" and rt in {NAT, INT}:
                return lt
            if isinstance(lt, (MatrixType, Mat2Type)) and e.op == "pow" and rt == NAT:
                return lt

            if e.op == "pow":
                if not is_numeric(lt):
                    self._err("TYPE_MISMATCH", f"Exponentiation base must be numeric, received `{lt.render_ir()}`.", e.span, ir_node_id)
                    return None
                if rt not in {NAT, INT}:
                    self._err("TYPE_MISMATCH", f"Exponent must be an integer/natural number, received `{rt.render_ir()}`.", e.span, ir_node_id)
                    return None
                return lt

            if not (is_numeric(lt) and is_numeric(rt)) and not (lt == ENNREAL and rt == ENNREAL):
                self._err(
                    "TYPE_MISMATCH",
                    f"Arithmetic operator `{e.op}` expects compatible algebraic expressions, received `{lt.render_ir()}` and `{rt.render_ir()}`.",
                    e.span,
                    ir_node_id,
                )
                return None

            common = common_numeric_type(lt, rt)
            assert common is not None

            if e.op == "div":
                res_ty = common if is_field(common) else RAT
                if not self._has_nonzero_assumption(e.right, assumed_props):
                    self._add_obligation(
                        Compare("ne", e.right, IntLit(0)),
                        f"denominator `{format_expr(e.right)}` must be proved nonzero",
                        ir_node_id,
                        e.span,
                    )
                return res_ty

            return common

        if isinstance(e, CallExpr):
            if e.func in TRANSCENDENTAL_FUNCS and not self.registry.has_mathlib:
                self._err(
                    "UNSUPPORTED_WITHOUT_MATHLIB",
                    f"Analytic function `{e.func}` requires Mathlib real analysis (not installed in current `lean4-std` profile).",
                    e.span,
                    ir_node_id,
                    hint="Install Mathlib in `lakefile.lean` to verify transcendental/analytic theorems, or reformulate algebraically.",
                )
                return None
            if e.func == "mat2":
                if len(e.args) != 4:
                    self._err("INVALID_MAT2", "`mat2(a11, a12, a21, a22)` requires exactly 4 entries.", e.span, ir_node_id)
                    return None
                tys = [self._infer_expr(a, env, assumed_props, ir_node_id) for a in e.args]
                if any(t is None for t in tys):
                    return None
                acc = tys[0]
                assert acc is not None
                for t in tys[1:]:
                    assert t is not None
                    acc = common_numeric_type(acc, t)
                    if acc is None:
                        self._err("TYPE_MISMATCH", "All entries of `mat2(...)` must have compatible numeric types.", e.span, ir_node_id)
                        return None
                return Mat2Type(acc)
            if e.func in {"det", "trace", "transpose", "conj_transpose"}:
                if len(e.args) != 1:
                    self._err("INVALID_MATRIX_OP", f"`{e.func}(A)` expects 1 matrix argument.", e.span, ir_node_id)
                    return None
                at = self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                if at is None:
                    return None
                if isinstance(at, (Mat2Type, MatrixType)):
                    return at if e.func in {"transpose", "conj_transpose"} else at.elem
                self._err("TYPE_MISMATCH", f"`{e.func}` expects a matrix type, received `{at.render_ir()}`.", e.span, ir_node_id)
                return None

            # General Mathlib mathematical operations
            if e.func == "inner" and len(e.args) == 2:
                self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                self._infer_expr(e.args[1], env, assumed_props, ir_node_id)
                return REAL
            if e.func in {"norm", "op_norm", "abs", "re", "im", "norm_sq", "real_cast"} and len(e.args) == 1:
                self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                return REAL
            if e.func == "conj" and len(e.args) == 1:
                at = self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                return at or COMPLEX
            if e.func == "smul" and len(e.args) == 2:
                self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                return self._infer_expr(e.args[1], env, assumed_props, ir_node_id)
            if e.func == "proj" and len(e.args) == 2:
                self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                return self._infer_expr(e.args[1], env, assumed_props, ir_node_id)
            if e.func == "comp" and len(e.args) == 2:
                st = self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                tt = self._infer_expr(e.args[1], env, assumed_props, ir_node_id)
                if isinstance(st, BoundedLinearMapType) and isinstance(tt, BoundedLinearMapType):
                    return BoundedLinearMapType(tt.domain, st.codomain)
                if isinstance(st, LinearMapType) and isinstance(tt, LinearMapType):
                    return LinearMapType(st.ring, tt.domain, st.codomain)
                return st
            if e.func == "union" and len(e.args) == 2:
                at = self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                self._infer_expr(e.args[1], env, assumed_props, ir_node_id)
                return at
            if e.func == "inv" and len(e.args) == 1:
                return self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
            if e.func in {"one", "zero"} and len(e.args) == 0:
                return INT

            # Application of bound callable variable (Fn, LinearMap, BoundedLinearMap, GroupHom, Measure)
            if e.func in env and len(e.args) == 1:
                fty = env[e.func]
                self._infer_expr(e.args[0], env, assumed_props, ir_node_id)
                if isinstance(fty, (FnType, LinearMapType, BoundedLinearMapType, GroupHomType)):
                    return fty.codomain
                if isinstance(fty, MeasureType):
                    return ENNREAL

            self._err("UNKNOWN_FUNCTION", f"Unknown mathematical function `{e.func}`.", e.span, ir_node_id)
            return None

        if isinstance(e, LambdaExpr):
            inner_env = dict(env)
            dom_ty = e.var_type or REAL
            inner_env[e.var] = dom_ty
            cod_ty = self._infer_expr(e.body, inner_env, assumed_props, ir_node_id) or REAL
            return FnType(dom_ty, cod_ty)

        if isinstance(e, FinSumExpr):
            lt = self._infer_expr(e.lower, env, assumed_props, ir_node_id, NAT)
            ut = self._infer_expr(e.upper, env, assumed_props, ir_node_id, NAT)
            if lt not in {NAT, INT} or ut not in {NAT, INT}:
                self._err("TYPE_MISMATCH", "Finite sum bounds must be natural numbers.", e.span, ir_node_id)
                return None
            inner_env = dict(env)
            inner_env[e.var] = NAT
            bt = self._infer_expr(e.body, inner_env, assumed_props, ir_node_id)
            if bt is None or not is_numeric(bt):
                self._err("TYPE_MISMATCH", "Finite sum body must be numeric.", e.span, ir_node_id)
                return None
            return bt

        return None

    def _check_prop(
        self,
        p: PropExpr,
        env: dict[str, MathType],
        assumed_props: list[PropExpr],
        ir_node_id: str | None = None,
    ) -> None:
        if isinstance(p, PropLit):
            return
        if isinstance(p, PropVar):
            if p.name not in env:
                self._err(
                    "UNBOUND_PROP_VAR",
                    f"Unbound propositional variable `{p.name}`.",
                    p.span,
                    ir_node_id,
                )
            elif env[p.name] != PROP:
                self._err(
                    "TYPE_MISMATCH",
                    f"Expected proposition (`Prop`), received `{p.name} : {env[p.name].render_ir()}`.",
                    p.span,
                    ir_node_id,
                )
            return
        if isinstance(p, Compare):
            lt = self._infer_expr(p.left, env, assumed_props, ir_node_id)
            rt = self._infer_expr(p.right, env, assumed_props, ir_node_id)
            if lt is None or rt is None:
                return
            if p.op in {"eq", "ne"}:
                if lt == rt:
                    return
                if common_numeric_type(lt, rt) is not None:
                    return
                if isinstance(lt, Mat2Type) and isinstance(rt, Mat2Type) and common_numeric_type(lt.elem, rt.elem) is not None:
                    return
                if isinstance(lt, MatrixType) and isinstance(rt, MatrixType) and lt.dim == rt.dim:
                    return
                self._err(
                    "TYPE_MISMATCH",
                    f"Cannot compare incompatible types `{lt.render_ir()}` and `{rt.render_ir()}`.",
                    p.span,
                    ir_node_id,
                )
            else:
                if not (is_ordered_numeric(lt) and is_ordered_numeric(rt)):
                    self._err(
                        "TYPE_MISMATCH",
                        f"Order relation `{p.op}` requires ordered numeric expressions, received `{lt.render_ir()}` and `{rt.render_ir()}`.",
                        p.span,
                        ir_node_id,
                    )
            return
        if isinstance(p, PredicateProp):
            for a in p.args:
                self._infer_expr(a, env, assumed_props, ir_node_id)
            return
        if isinstance(p, InSet):
            et = self._infer_expr(p.element, env, assumed_props, ir_node_id)
            st = self._infer_expr(p.set_expr, env, assumed_props, ir_node_id)
            if et is None or st is None:
                return
            if not isinstance(st, SetType):
                self._err("TYPE_MISMATCH", f"Right-hand side of `in` must be `Set[T]`, received `{st.render_ir()}`.", p.span, ir_node_id)
                return
            if et != st.elem and common_numeric_type(et, st.elem) is None:
                self._err("TYPE_MISMATCH", f"Set membership type mismatch: `{et.render_ir()}` vs `Set[{st.elem.render_ir()}]`.", p.span, ir_node_id)
            return
        if isinstance(p, NotProp):
            self._check_prop(p.operand, env, assumed_props, ir_node_id)
            return
        if isinstance(p, LogicOp):
            self._check_prop(p.left, env, assumed_props, ir_node_id)
            inner_assumed = list(assumed_props)
            if p.op == "implies":
                inner_assumed.append(p.left)
            self._check_prop(p.right, env, inner_assumed, ir_node_id)
            return
        if isinstance(p, Quantifier):
            inner_env = dict(env)
            inner_env[p.var] = p.var_type
            self._check_prop(p.body, inner_env, assumed_props, ir_node_id)
            return

    def _classify_goal(self, prop: PropExpr, env: dict[str, MathType], node: HaveNode) -> str:
        """Select a semantic goal class to guide backend tactic choice."""
        if node.rule == "theorem" or node.theorem_ref is not None:
            return "theorem_app"
        if node.rule == "witness" or node.witness is not None:
            return "quantifier_exists"
        if isinstance(prop, Quantifier) and prop.quant == "exists":
            return "quantifier_exists"
        if isinstance(prop, (LogicOp, NotProp, PropVar, PropLit)):
            return "logic_prop"
        if isinstance(prop, Compare):
            # Detect `0 <= x^2`
            if (
                prop.op == "le"
                and isinstance(prop.left, IntLit)
                and prop.left.value == 0
                and isinstance(prop.right, BinOp)
                and prop.right.op == "pow"
                and isinstance(prop.right.right, IntLit)
                and prop.right.right.value == 2
            ):
                return "sq_nonneg"
            if self._expr_has_finsum(prop.left) or self._expr_has_finsum(prop.right):
                return "fin_sum"
            if self._expr_has_matrix(prop.left, env) or self._expr_has_matrix(prop.right, env):
                return "matrix_id"
            if self._expr_has_div(prop.left) or self._expr_has_div(prop.right):
                return "field_div"
            if prop.op == "eq":
                return "poly_eq"
            # Check if purely Nat/Int linear arithmetic
            if not self.ir.uses_real and self._is_linear_int_nat(prop, env):
                return "linear_nat_int"
            return "ordered_ring_ineq"
        return "general"

    def _expr_has_finsum(self, e: Expr) -> bool:
        if isinstance(e, FinSumExpr):
            return True
        if isinstance(e, UnaryOp):
            return self._expr_has_finsum(e.operand)
        if isinstance(e, BinOp):
            return self._expr_has_finsum(e.left) or self._expr_has_finsum(e.right)
        if isinstance(e, CallExpr):
            return any(self._expr_has_finsum(a) for a in e.args)
        return False

    def _expr_has_matrix(self, e: Expr, env: dict[str, MathType]) -> bool:
        if isinstance(e, Var):
            return isinstance(env.get(e.name), Mat2Type)
        if isinstance(e, CallExpr):
            return e.func in {"det", "trace", "transpose", "mat2"} or any(self._expr_has_matrix(a, env) for a in e.args)
        if isinstance(e, BinOp):
            return self._expr_has_matrix(e.left, env) or self._expr_has_matrix(e.right, env)
        if isinstance(e, UnaryOp):
            return self._expr_has_matrix(e.operand, env)
        return False

    def _expr_has_div(self, e: Expr) -> bool:
        if isinstance(e, BinOp):
            return e.op == "div" or self._expr_has_div(e.left) or self._expr_has_div(e.right)
        if isinstance(e, UnaryOp):
            return self._expr_has_div(e.operand)
        if isinstance(e, CallExpr):
            return any(self._expr_has_div(a) for a in e.args)
        return False

    def _is_linear_int_nat(self, p: Compare, env: dict[str, MathType]) -> bool:
        def ok(e: Expr) -> bool:
            if isinstance(e, IntLit):
                return True
            if isinstance(e, Var):
                return env.get(e.name) in {NAT, INT}
            if isinstance(e, UnaryOp):
                return ok(e.operand)
            if isinstance(e, BinOp):
                if e.op in {"add", "sub"}:
                    return ok(e.left) and ok(e.right)
                if e.op == "mul":
                    return (isinstance(e.left, IntLit) and ok(e.right)) or (isinstance(e.right, IntLit) and ok(e.left))
                return False
            return False

        return ok(p.left) and ok(p.right)

    def _check_nodes(
        self,
        nodes: list[IRNode],
        env: dict[str, MathType],
        assumed_props: list[PropExpr],
    ) -> None:
        for node in nodes:
            if isinstance(node, LetVarNode):
                assert node.expr is not None
                inferred = self._infer_expr(node.expr, env, assumed_props, node.node_id, node.ty)
                if node.ty is not None and inferred is not None:
                    if node.ty != inferred and common_numeric_type(node.ty, inferred) is None:
                        self._err(
                            "TYPE_MISMATCH",
                            f"Local binding `{node.var_name}` declared as `{node.ty.render_ir()}` but expression has type `{inferred.render_ir()}`.",
                            node.span,
                            node.node_id,
                        )
                env[node.var_name] = node.ty or inferred or INT
            elif isinstance(node, AssumeNode):
                assert node.prop is not None
                self._check_prop(node.prop, env, assumed_props, node.node_id)
                assumed_props.append(node.prop)
            elif isinstance(node, HaveNode):
                assert node.prop is not None
                self._check_prop(node.prop, env, assumed_props, node.node_id)
                if node.theorem_ref is not None:
                    entry = self.registry.resolve(node.theorem_ref)
                    if entry is None:
                        self._err(
                            "UNKNOWN_THEOREM",
                            f"Theorem `{node.theorem_ref}` is not present in the verified Lean/{self.registry.profile} environment.",
                            node.span,
                            node.node_id,
                            hint="Use a verified theorem from MORPH's environment registry; MORPH never fabricates theorem names.",
                        )
                    for arg in node.theorem_args:
                        self._infer_expr(arg, env, assumed_props, node.node_id)
                if node.witness is not None:
                    self._infer_expr(node.witness, env, assumed_props, node.node_id)
                node.goal_class = self._classify_goal(node.prop, env, node)
                assumed_props.append(node.prop)
            elif isinstance(node, CertifyNode):
                assert node.prop is not None
                self._check_prop(node.prop, env, assumed_props, node.node_id)
                assumed_props.append(node.prop)
            elif isinstance(node, ContradictionNode):
                if node.goal is not None:
                    self._check_prop(node.goal, env, assumed_props, node.node_id)
            elif isinstance(node, CaseSplitNode):
                assert node.condition is not None
                self._check_prop(node.condition, env, assumed_props, node.node_id)
                self._check_nodes(
                    node.then_nodes,
                    dict(env),
                    list(assumed_props) + [node.condition],
                )
                self._check_nodes(
                    node.else_nodes,
                    dict(env),
                    list(assumed_props) + [NotProp(node.condition)],
                )
                if node.goal is not None:
                    self._check_prop(node.goal, env, assumed_props, node.node_id)
                    assumed_props.append(node.goal)
            elif isinstance(node, InductionNode):
                if node.target_var not in env:
                    self._err(
                        "UNBOUND_INDUCTION_VAR",
                        f"Induction target `{node.target_var}` is not a bound variable in scope.",
                        node.span,
                        node.node_id,
                    )
                elif env[node.target_var] != NAT:
                    self._err(
                        "INVALID_INDUCTION_TYPE",
                        f"Structural induction requires a `Nat` variable, received `{node.target_var} : {env[node.target_var].render_ir()}`.",
                        node.span,
                        node.node_id,
                    )
                self._check_nodes(node.base_nodes, dict(env), list(assumed_props))
                step_env = dict(env)
                step_env[node.ind_var] = NAT
                self._check_nodes(node.step_nodes, step_env, list(assumed_props))


def typecheck_ir(ir: ProofIR, registry: TheoremRegistry) -> TypeCheckResult:
    """Run bidirectional type checking and obligation analysis on `ProofIR`."""
    return _IRTypeChecker(ir, registry).run()
