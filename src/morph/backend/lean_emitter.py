"""Scope-aware Lean 4 source code generator with line-level SourceMap.

Supports both profiles:
- `lean-core`: Lean 4.36.0 + `Init` + `Std` + `MorphRuntime` (zero external dependencies)
- `lean-mathlib`: Lean 4.35.0-rc2 + minimal targeted Mathlib imports + Mathlib tactics
  (`ring`, `linarith`, `nlinarith`, `positivity`, `field_simp`, `omega`, `norm_num`, `simp`, `decide`)

Never hardcodes benchmark-specific Lean output; every theorem is lowered generically
from its normalized Typed Proof IR and resolved against the live environment.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass

from ..ast_nodes import (
    BinOp,
    BoolLit,
    CallExpr,
    Compare,
    Expr,
    FinSumExpr,
    FintypeCardExpr,
    IdealSpanExpr,
    TensorProductTmulExpr,
    NatCardExpr,
    InSet,
    IntLit,
    LambdaExpr,
    LeanExprSyntax,
    LeanExprSyntaxNode,
    LogicOp,
    LeanPropSyntax,
    LinearMapRTensorExpr,
    TypedMapApplicationExpr,
    NotProp,
    PredicateProp,
    PropExpr,
    PropLit,
    PropVar,
    Quantifier,
    RatLit,
    UnaryOp,
    Var,
    format_prop,
    normalize_prop,
)
from ..diagnostics import SourceMap, SourceSpan
from ..env_config import PROFILE_MATHLIB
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
    TypedBinder,
)
from ..passes.theorem_registry import TheoremRegistry
from ..types import (
    COMPLEX,
    ENNREAL,
    FinIndexType,
    FinsuppType,
    ModuleFinrank,
    LeanTypeExpr,
    UniverseType,
    INT,
    NAT,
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
)


@dataclass
class EmittedLean:
    code: str
    source_map: SourceMap
    theorem_name: str
    profile: str
    fingerprint: str
    imports: tuple[str, ...] = ()
    statement_type: str = ""


def _collect_space_types(ty: MathType, out: dict[str, SpaceType]) -> None:
    if isinstance(ty, SpaceType):
        out.setdefault(ty.name, ty)
    elif isinstance(ty, (SetType, Mat2Type, MatrixType)):
        _collect_space_types(ty.elem, out)
    elif isinstance(ty, FnType):
        _collect_space_types(ty.domain, out)
        _collect_space_types(ty.codomain, out)
    elif isinstance(ty, LinearMapType):
        _collect_space_types(ty.ring, out)
        _collect_space_types(ty.domain, out)
        _collect_space_types(ty.codomain, out)
    elif isinstance(ty, (BoundedLinearMapType, GroupHomType)):
        _collect_space_types(ty.domain, out)
        _collect_space_types(ty.codomain, out)
    elif isinstance(ty, (SubspaceType, MeasureType)):
        _collect_space_types(ty.space, out)


def _walk_expr_tags(e: Expr, tags: set[str]) -> None:
    if isinstance(e, UnaryOp):
        _walk_expr_tags(e.operand, tags)
    elif isinstance(e, BinOp):
        _walk_expr_tags(e.left, tags)
        _walk_expr_tags(e.right, tags)
    elif isinstance(e, CallExpr):
        tags.add(f"fn:{e.func}")
        for a in e.args:
            _walk_expr_tags(a, tags)
    elif isinstance(e, LambdaExpr):
        _walk_expr_tags(e.body, tags)
    elif isinstance(e, FinSumExpr):
        tags.add("finsum_range" if e.exclusive_upper else "finsum")
        _walk_expr_tags(e.lower, tags)
        _walk_expr_tags(e.upper, tags)
        _walk_expr_tags(e.body, tags)
    elif isinstance(e, NatCardExpr):
        tags.add("nat_card")
        if isinstance(e.arg_type, FinsuppType):
            tags.add("finsupp")
            if isinstance(e.arg_type.index_type, FinIndexType) and isinstance(
                e.arg_type.index_type.bound, ModuleFinrank
            ):
                tags.add("module_finrank")
    elif isinstance(e, FintypeCardExpr):
        tags.add("fintype_card")
    elif isinstance(e, TensorProductTmulExpr):
        tags.add("tensor_product_tmul")
    elif isinstance(e, LinearMapRTensorExpr):
        tags.add("linear_map_rtensor")
    elif isinstance(e, TypedMapApplicationExpr):
        tags.add("typed_map_application")
        tags.add(f"map_kind:{e.map_kind}")
    elif isinstance(e, IdealSpanExpr):
        tags.add("ideal_span")


def _walk_prop_tags(p: PropExpr, tags: set[str]) -> None:
    if isinstance(p, Compare):
        _walk_expr_tags(p.left, tags)
        _walk_expr_tags(p.right, tags)
    elif isinstance(p, InSet):
        _walk_expr_tags(p.element, tags)
        _walk_expr_tags(p.set_expr, tags)
    elif isinstance(p, PredicateProp):
        tags.add(f"pred:{p.pred}")
        for a in p.args:
            _walk_expr_tags(a, tags)
    elif isinstance(p, NotProp):
        _walk_prop_tags(p.operand, tags)
    elif isinstance(p, LogicOp):
        _walk_prop_tags(p.left, tags)
        _walk_prop_tags(p.right, tags)
    elif isinstance(p, Quantifier):
        _walk_prop_tags(p.body, tags)


def _walk_nodes_tags(nodes: list[IRNode], tags: set[str]) -> None:
    for n in nodes:
        if isinstance(n, LetVarNode) and n.expr:
            _walk_expr_tags(n.expr, tags)
        elif isinstance(n, (AssumeNode, HaveNode, CertifyNode)) and n.prop:
            _walk_prop_tags(n.prop, tags)
        elif isinstance(n, CaseSplitNode):
            if n.condition:
                _walk_prop_tags(n.condition, tags)
            _walk_nodes_tags(n.then_nodes, tags)
            _walk_nodes_tags(n.else_nodes, tags)
        elif isinstance(n, InductionNode):
            _walk_nodes_tags(n.base_nodes, tags)
            _walk_nodes_tags(n.step_nodes, tags)


def select_mathlib_imports(ir: ProofIR) -> list[str]:
    """Derive minimal required Mathlib imports from IR types and AST operations."""
    imports: list[str] = [
        "Mathlib.Tactic.Ring",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.FieldSimp",
        "Mathlib.Tactic.NormNum",
    ]
    tags: set[str] = set()
    spaces: dict[str, SpaceType] = {}

    for b in ir.binders:
        _collect_space_types(b.ty, spaces)
        if b.ty == REAL or (isinstance(b.ty, FnType) and (b.ty.domain == REAL or b.ty.codomain == REAL)):
            tags.add("real")
        if b.ty == COMPLEX:
            tags.add("complex")
        if isinstance(b.ty, (MatrixType, Mat2Type)):
            tags.add("matrix")
        if isinstance(b.ty, LinearMapType):
            tags.add("linear_map")
        if isinstance(b.ty, BoundedLinearMapType):
            tags.add("op_norm")
        if isinstance(b.ty, GroupHomType):
            tags.add("group")
        if isinstance(b.ty, SubspaceType):
            tags.add("projection")
        if isinstance(b.ty, MeasureType):
            tags.add("measure")
        if isinstance(b.ty, ZModType):
            tags.add("zmod")

    for sp in spaces.values():
        if sp.structure_kind == "VectorSpace":
            tags.add("linear_map")
            tags.add("real")
        elif sp.structure_kind == "InnerProductSpace":
            tags.add("inner")
            tags.add("real")
        elif sp.structure_kind == "FiniteInnerSpace":
            tags.add("inner")
            tags.add("spectral")
            tags.add("real")
        elif sp.structure_kind == "NormedSpace":
            tags.add("op_norm")
            tags.add("real")
        elif sp.structure_kind == "Group":
            tags.add("group")
        elif sp.structure_kind == "CommRing":
            tags.add("ring")
        elif sp.structure_kind == "MeasureSpace":
            tags.add("measure")

    for a in ir.assumptions:
        _walk_prop_tags(a.prop, tags)
    _walk_prop_tags(ir.conclusion, tags)
    _walk_nodes_tags(ir.nodes, tags)

    if "real" in tags or ir.uses_real:
        imports.append("Mathlib.Data.Real.Basic")
    if "complex" in tags or "fn:conj" in tags or "fn:norm_sq" in tags:
        imports.append("Mathlib.Basic.Complex.Basic")
    if "matrix" in tags or "fn:det" in tags or "fn:trace" in tags or "fn:conj_transpose" in tags or "pred:pos_semidef" in tags:
        imports.append("Mathlib.LinearAlgebra.Matrix.Determinant.Basic")
        imports.append("Mathlib.LinearAlgebra.Matrix.Trace")
    if "pred:pos_semidef" in tags:
        imports.append("Mathlib.LinearAlgebra.Matrix.PosDef")
        imports.append("Mathlib.Algebra.Order.Star.Real")
    if "linear_map" in tags:
        imports.append("Mathlib.Algebra.Module.LinearMap.Basic")
    if "inner" in tags or "fn:inner" in tags:
        imports.append("Mathlib.Analysis.InnerProductSpace.Basic")
    if "projection" in tags or "fn:proj" in tags:
        imports.append("Mathlib.Analysis.InnerProductSpace.Projection.Basic")
    if "spectral" in tags or "pred:is_symmetric" in tags:
        imports.append("Mathlib.Analysis.InnerProductSpace.Adjoint")
    if "op_norm" in tags or "fn:op_norm" in tags:
        imports.append("Mathlib.Analysis.Normed.Operator.Basic")
    if "group" in tags:
        imports.append("Mathlib.Algebra.Group.Hom.Defs")
    if "nat_card" in tags:
        imports.append("Mathlib.SetTheory.Cardinal.Finite")
    if "finsupp" in tags:
        imports.append("Mathlib.Data.Finsupp.Basic")
    if "module_finrank" in tags:
        imports.append("Mathlib.LinearAlgebra.Dimension.Finrank")
    if "linear_map_rtensor" in tags:
        imports.append("Mathlib.LinearAlgebra.TensorProduct.Map")
    if "zmod" in tags:
        imports.append("Mathlib.Data.ZMod.Basic")
    if "pred:congr_mod" in tags:
        imports.append("Mathlib.Data.Int.ModEq")
    if "pred:continuous" in tags or "pred:tendsto_at_top" in tags:
        imports.append("Mathlib.Topology.Instances.Real.Lemmas")
        imports.append("Mathlib.Topology.Algebra.Ring.Basic")
    if "finsum" in tags or "finsum_range" in tags:
        imports.append("Mathlib.Algebra.BigOperators.Group.Finset.Basic")
        imports.append("Mathlib.Algebra.Order.BigOperators.Group.Finset")
    if "measure" in tags or "pred:subset" in tags:
        imports.append("Mathlib.MeasureTheory.Measure.MeasureSpaceDef")

    # Deduplicate while preserving order
    deduped: list[str] = []
    for imp in imports:
        if imp not in deduped:
            deduped.append(imp)
    return deduped


class _LeanEmitter:
    def __init__(
        self,
        ir: ProofIR,
        registry: TheoremRegistry,
        source_text: str = "",
        real_param: str = "R",
        cert_bundle=None,
        matrix_bundle=None,
        oracle_statement: str | None = None,
        verified_proof_term: str | None = None,
        statement_alias_name: str | None = None,
    ) -> None:
        self.ir = ir
        self.registry = registry
        self.profile = registry.profile
        self.is_mathlib = self.profile == PROFILE_MATHLIB
        self.real_param = real_param
        self.source_text = source_text
        self.cert_bundle = cert_bundle
        self.matrix_bundle = matrix_bundle
        self.oracle_statement = oracle_statement
        self.verified_proof_term = verified_proof_term
        self.statement_alias_name = statement_alias_name
        self.lines: list[str] = []
        self.source_map = SourceMap()
        self.var_types: dict[str, MathType] = {b.name: b.ty for b in ir.binders}
        self._local_id_names = (
            set(ir.telescope_order)
            | {binder.name for binder in ir.binders}
            | {assumption.name for assumption in ir.assumptions}
            | {
                constraint.binder_name
                for constraint in ir.typeclass_constraints
                if constraint.binder_name is not None
            }
        )
        self.selected_imports: list[str] = []

    def _emit(
        self,
        text: str,
        ir_node_id: str | None = None,
        role: str = "code",
        span: SourceSpan | None = None,
        description: str = "",
    ) -> int:
        start = len(self.lines) + 1
        sublines = text.splitlines() if text else [""]
        self.lines.extend(sublines)
        end = len(self.lines)
        if ir_node_id is not None:
            self.source_map.add(start, end, ir_node_id, role, span, description)
        return start

    def _render_type(self, ty: MathType) -> str:
        return ty.render_lean(profile=self.profile, real_param=self.real_param)

    def _render_expr(self, e: Expr, env: dict[str, MathType]) -> str:
        if isinstance(e, IntLit):
            return f"({e.value})" if e.value < 0 else str(e.value)
        if isinstance(e, RatLit):
            if self.ir.uses_real:
                rty = self._render_type(REAL)
                return f"(({e.num} : {rty}) / ({e.den} : {rty}))"
            return f"(({e.num} : Rat) / ({e.den} : Rat))"
        if isinstance(e, BoolLit):
            return "true" if e.value else "false"
        if isinstance(e, Var):
            return e.name
        if isinstance(e, UnaryOp):
            if e.op == "neg":
                return f"(-{self._render_expr(e.operand, env)})"
            return f"{e.op} ({self._render_expr(e.operand, env)})"
        if isinstance(e, BinOp):
            l = self._render_expr(e.left, env)
            r = self._render_expr(e.right, env)
            sym = {"add": "+", "sub": "-", "mul": "*", "div": "/", "pow": "^"}[e.op]
            return f"({l} {sym} {r})"
        if isinstance(e, LambdaExpr):
            inner_env = dict(env)
            inner_env[e.var] = e.var_type or REAL
            return f"(fun {e.var} => {self._render_expr(e.body, inner_env)})"
        if isinstance(e, CallExpr):
            if e.func == "det":
                arg = self._render_expr(e.args[0], env)
                return f"(Matrix.det {arg})" if self.is_mathlib else f"(Morph.Mat2.det {arg})"
            if e.func == "trace":
                arg = self._render_expr(e.args[0], env)
                return f"(Matrix.trace {arg})" if self.is_mathlib else f"(Morph.Mat2.trace {arg})"
            if e.func == "transpose":
                arg = self._render_expr(e.args[0], env)
                return f"(Matrix.transpose {arg})" if self.is_mathlib else f"(Morph.Mat2.transpose {arg})"
            if e.func == "conj_transpose":
                arg = self._render_expr(e.args[0], env)
                return f"(Matrix.conjTranspose {arg})"
            if e.func == "mat2":
                a = " ".join(self._render_expr(arg, env) for arg in e.args)
                return f"(Morph.Mat2.mk {a})"
            if e.func == "inner":
                x = self._render_expr(e.args[0], env)
                y = self._render_expr(e.args[1], env)
                return f"(inner ℝ {x} {y})"
            if e.func in {"norm", "op_norm"}:
                x = self._render_expr(e.args[0], env)
                return f"(‖{x}‖)"
            if e.func == "abs":
                x = self._render_expr(e.args[0], env)
                return f"(|{x}|)"
            if e.func == "smul":
                c = self._render_expr(e.args[0], env)
                x = self._render_expr(e.args[1], env)
                return f"({c} • {x})"
            if e.func == "conj":
                z = self._render_expr(e.args[0], env)
                return f"(starRingEnd ℂ {z})"
            if e.func == "re":
                return f"({self._render_expr(e.args[0], env)}).re"
            if e.func == "im":
                return f"({self._render_expr(e.args[0], env)}).im"
            if e.func == "norm_sq":
                return f"(Complex.normSq {self._render_expr(e.args[0], env)})"
            if e.func == "real_cast":
                return f"(({self._render_expr(e.args[0], env)} : ℝ))"
            if e.func == "proj":
                k = self._render_expr(e.args[0], env)
                x = self._render_expr(e.args[1], env)
                return f"({k}.starProjection {x})"
            if e.func == "comp":
                s = self._render_expr(e.args[0], env)
                t = self._render_expr(e.args[1], env)
                return f"({s}.comp {t})"
            if e.func == "union":
                a = self._render_expr(e.args[0], env)
                b = self._render_expr(e.args[1], env)
                return f"({a} ∪ {b})"
            if e.func == "inv":
                return f"({self._render_expr(e.args[0], env)})⁻¹"
            if e.func == "one":
                return "1"
            if e.func == "zero":
                return "0"
            # General function / linear map / hom / measure application
            args_s = " ".join(self._render_expr(arg, env) for arg in e.args)
            return f"({e.func} {args_s})"
        if isinstance(e, FinSumExpr):
            inner_env = dict(env)
            inner_env[e.var] = NAT
            upper = self._render_expr(e.upper, env)
            body = self._render_expr(e.body, inner_env)
            if self.is_mathlib:
                rng = f"(Finset.range {upper})" if e.exclusive_upper else f"(Finset.range ({upper} + 1))"
                return f"(Finset.sum {rng} (fun {e.var} => {body}))"
            if self._expr_uses_int(e.body, inner_env):
                return f"(Morph.finSumInt {upper} (fun {e.var} => {body}))"
            return f"(Morph.finSumNat {upper} (fun {e.var} => {body}))"
        if isinstance(e, NatCardExpr):
            return f"(Nat.card ({self._render_type(e.arg_type)}))"
        if isinstance(e, FintypeCardExpr):
            if e.instance_binder is not None:
                return f"(@Fintype.card {self._render_type(e.arg_type)} {e.instance_binder})"
            return f"(Fintype.card ({self._render_type(e.arg_type)}))"
        if isinstance(e, TensorProductTmulExpr):
            args = (
                e.scalar_type,
                e.scalar_ring_evidence,
                e.left_type,
                e.right_type,
                e.left_add_monoid_evidence,
                e.right_add_monoid_evidence,
                e.left_module_evidence,
                e.right_module_evidence,
                e.left_value,
                e.right_value,
            )
            return "(@_root_.TensorProduct.tmul " + " ".join(args) + ")"
        if isinstance(e, LinearMapRTensorExpr):
            scope_names = self._local_id_names | set(env)
            bound_names = frozenset(env)
            missing = set(e.local_dependencies) - scope_names
            if missing:
                raise ValueError("rTensor references unknown local identities: " + ", ".join(sorted(missing)))
            head = "@_root_.LinearMap.rTensor"
            if e.universe_levels:
                head += ".{" + ", ".join(e.universe_levels) + "}"
            args = (
                e.scalar_type, e.scalar_semiring_evidence, e.factor_type,
                e.source_type, e.target_type, e.factor_add_comm_monoid_evidence,
                e.source_add_comm_monoid_evidence, e.target_add_comm_monoid_evidence,
                e.factor_module_evidence, e.source_module_evidence,
                e.target_module_evidence, e.linear_map,
            )
            rendered = [self._render_lean_expr_syntax(arg, bound_names) for arg in args]
            if e.application_argument is not None:
                rendered.append(self._render_lean_expr_syntax(e.application_argument, bound_names))
            return "(" + head + " " + " ".join(rendered) + ")"
        if isinstance(e, TypedMapApplicationExpr):
            if e.map_kind not in {
                "DFunLike", "LinearMap", "MonoidHom", "RingHom", "RingEquiv",
                "LinearEquiv", "AlgHom", "Equiv",
            }:
                raise ValueError(f"unsupported typed map kind: {e.map_kind}")
            scope_names = self._local_id_names | set(env)
            bound_names = frozenset(env)
            missing = set(e.local_dependencies) - scope_names
            if missing:
                raise ValueError("typed map application references unknown local identities: " + ", ".join(sorted(missing)))
            fn = self._render_lean_expr_syntax(e.function, bound_names)
            arg = self._render_lean_expr_syntax(e.argument, bound_names)
            return f"(({fn}) ({arg}))"
        if isinstance(e, IdealSpanExpr):
            scope_names = self._local_id_names | set(env)
            bound_names = frozenset(env)
            missing = set(e.local_dependencies) - scope_names
            if missing:
                raise ValueError("Ideal.span references unknown local identities: " + ", ".join(sorted(missing)))
            args = (e.ring_type, e.semiring_evidence, e.generators)
            rendered = [self._render_lean_expr_syntax(arg, bound_names) for arg in args]
            return "(@_root_.Ideal.span " + " ".join(rendered) + ")"
        if isinstance(e, LeanExprSyntax):
            scope_names = self._local_id_names | set(env)
            bound_names = frozenset(env)
            missing = set(e.local_dependencies) - scope_names
            if missing:
                raise ValueError("reified Lean expression references unknown local identities: " + ", ".join(sorted(missing)))
            return self._render_lean_expr_syntax(e.node, bound_names)
        raise ValueError(f"Cannot render expression {e!r}")

    def _render_lean_expr_syntax(
        self, node: LeanExprSyntaxNode, bound_names: frozenset[str] = frozenset()
    ) -> str:
        node.validate_shape(recursive=False)
        if node.kind == "const":
            suffix = ".{" + ", ".join(node.levels) + "}" if node.levels else ""
            return f"_root_.{node.name}{suffix}"
        if node.kind == "local":
            if not re.fullmatch(r"(?:[^\W\d]|_)[\w']*", node.local_id) or node.local_id == "_":
                raise ValueError("invalid emitted Lean local identity")
            if node.local_id not in bound_names and node.local_id not in self._local_id_names:
                raise ValueError(f"reified Lean expression references unknown local identity `{node.local_id}`")
            return node.local_id
        if node.kind == "nat":
            return str(node.value)
        if node.kind == "sort":
            return f"(Sort ({node.levels[0]}))"
        if node.kind == "app":
            if not node.children:
                raise ValueError("reified Lean application is missing its function")
            fn_node = node.children[0]
            fn = self._render_lean_expr_syntax(fn_node, bound_names)
            # The extracted arguments include implicits for local functions too.
            fn = "@" + fn
            args = [self._render_lean_expr_syntax(arg, bound_names) for arg in node.children[1:]]
            suffix = " " + " ".join(args) if args else ""
            return f"({fn}{suffix})"
        if node.kind == "proj":
            value = self._render_lean_expr_syntax(node.children[0], bound_names)
            return f"(({value}).{node.value + 1})"
        if node.kind in ("lam", "forall"):
            domain = self._render_lean_expr_syntax(node.children[0], bound_names)
            body = self._render_lean_expr_syntax(node.children[1], bound_names | {node.name})
            binder = f"{{{node.name} : {domain}}}" if node.binder_info == "implicit" else (
                f"⦃{node.name} : {domain}⦄" if node.binder_info == "strictImplicit" else (
                    f"[{node.name} : {domain}]" if node.binder_info == "instImplicit" else f"({node.name} : {domain})"
                )
            )
            if node.kind == "lam":
                return f"(fun {binder} => {body})"
            return f"(∀ {binder}, {body})"
        if node.kind == "let":
            ty = self._render_lean_expr_syntax(node.children[0], bound_names)
            value = self._render_lean_expr_syntax(node.children[1], bound_names)
            body = self._render_lean_expr_syntax(node.children[2], bound_names | {node.name})
            return f"(let {node.name} : {ty} := {value}; {body})"
        raise ValueError(f"unsupported reified Lean syntax node `{node.kind}`")

    def _expr_uses_int(self, e: Expr, env: dict[str, MathType]) -> bool:
        if isinstance(e, IntLit):
            return e.value < 0
        if isinstance(e, Var):
            return env.get(e.name) == INT
        if isinstance(e, UnaryOp):
            return e.op == "neg" or self._expr_uses_int(e.operand, env)
        if isinstance(e, BinOp):
            return self._expr_uses_int(e.left, env) or self._expr_uses_int(e.right, env)
        return False

    def _render_prop(self, p: PropExpr, env: dict[str, MathType]) -> str:
        if isinstance(p, LeanPropSyntax):
            bound_names = frozenset(env)
            missing = set(p.local_dependencies) - self._local_id_names - set(env)
            if missing:
                raise ValueError("reified Lean proposition references unknown local identities: " + ", ".join(sorted(missing)))
            return self._render_lean_expr_syntax(p.node, bound_names)
        if isinstance(p, PropLit):
            return "True" if p.value else "False"
        if isinstance(p, PropVar):
            return p.name
        if isinstance(p, PredicateProp):
            if p.pred == "subset":
                return f"({self._render_expr(p.args[0], env)} ⊆ {self._render_expr(p.args[1], env)})"
            if p.pred == "congr_mod":
                a = self._render_expr(p.args[0], env)
                b = self._render_expr(p.args[1], env)
                n = self._render_expr(p.args[2], env)
                return f"({a} ≡ {b} [ZMOD {n}])"
            if p.pred == "continuous":
                return f"(Continuous {self._render_expr(p.args[0], env)})"
            if p.pred == "tendsto_at_top":
                f = self._render_expr(p.args[0], env)
                l = self._render_expr(p.args[1], env)
                return f"(Filter.Tendsto {f} Filter.atTop (nhds {l}))"
            if p.pred == "is_symmetric":
                return f"(LinearMap.IsSymmetric {self._render_expr(p.args[0], env)})"
            if p.pred == "mem":
                return f"({self._render_expr(p.args[0], env)} ∈ {self._render_expr(p.args[1], env)})"
            if p.pred == "pos_semidef":
                return f"(Matrix.PosSemidef {self._render_expr(p.args[0], env)})"
            args_s = " ".join(self._render_expr(a, env) for a in p.args)
            return f"({p.pred} {args_s})"
        if isinstance(p, Compare):
            op_map = {"eq": "=", "ne": "≠", "lt": "<", "le": "≤", "gt": ">", "ge": "≥"}
            l = self._render_expr(p.left, env)
            r = self._render_expr(p.right, env)
            if not self.is_mathlib:
                if isinstance(p.left, IntLit) and p.left.value == 0 and self._expr_needs_real_hint(p.right, env):
                    l = f"(0 : {self._render_type(REAL)})"
                elif isinstance(p.right, IntLit) and p.right.value == 0 and self._expr_needs_real_hint(p.left, env):
                    r = f"(0 : {self._render_type(REAL)})"
                elif isinstance(p.left, IntLit) and p.left.value == 0 and self._expr_needs_rat_hint(p.right, env):
                    l = "(0 : Rat)"
                elif isinstance(p.right, IntLit) and p.right.value == 0 and self._expr_needs_rat_hint(p.left, env):
                    r = "(0 : Rat)"
                elif isinstance(p.left, IntLit) and p.left.value == 0 and self._expr_uses_int(p.right, env):
                    l = "(0 : Int)"
                elif isinstance(p.right, IntLit) and p.right.value == 0 and self._expr_uses_int(p.left, env):
                    r = "(0 : Int)"
            return f"({l} {op_map[p.op]} {r})"
        if isinstance(p, InSet):
            el = self._render_expr(p.element, env)
            se = self._render_expr(p.set_expr, env)
            if self.is_mathlib:
                return f"({el} ∈ {se})"
            return f"({se} {el})"
        if isinstance(p, NotProp):
            return f"(¬ {self._render_prop(p.operand, env)})"
        if isinstance(p, LogicOp):
            sym = {"and": "∧", "or": "∨", "implies": "→", "iff": "↔"}[p.op]
            return f"({self._render_prop(p.left, env)} {sym} {self._render_prop(p.right, env)})"
        if isinstance(p, Quantifier):
            qsym = "∀" if p.quant == "forall" else "∃"
            inner_env = dict(env)
            inner_env[p.var] = p.var_type
            return f"({qsym} ({p.var} : {self._render_type(p.var_type)}), {self._render_prop(p.body, inner_env)})"
        raise ValueError(f"Cannot render proposition {p!r}")

    def _expr_needs_real_hint(self, e: Expr, env: dict[str, MathType]) -> bool:
        if isinstance(e, Var):
            return env.get(e.name) == REAL
        if isinstance(e, UnaryOp):
            return self._expr_needs_real_hint(e.operand, env)
        if isinstance(e, BinOp):
            return self._expr_needs_real_hint(e.left, env) or self._expr_needs_real_hint(e.right, env)
        return False

    def _expr_needs_rat_hint(self, e: Expr, env: dict[str, MathType]) -> bool:
        if isinstance(e, RatLit):
            return not self.ir.uses_real
        if isinstance(e, Var):
            return env.get(e.name) == RAT
        if isinstance(e, UnaryOp):
            return self._expr_needs_rat_hint(e.operand, env)
        if isinstance(e, BinOp):
            return self._expr_needs_rat_hint(e.left, env) or self._expr_needs_rat_hint(e.right, env)
        return False

    def _select_tactic(self, node: HaveNode, env: dict[str, MathType]) -> list[str]:
        """Select Lean tactics from IR rule, goal class, and environment-linked theorems."""
        assert node.prop is not None

        # 1. Explicit theorem / mathematical concept application (resolved via EnvironmentLinker!)
        if node.theorem_ref is not None:
            entry = self.registry.resolve(node.theorem_ref)
            if entry is not None:
                args_s = " ".join(self._render_expr(a, env) for a in node.theorem_args)
                deps_s = " ".join(node.deps)
                parts = [entry.lean_name]
                if args_s:
                    parts.append(args_s)
                if deps_s:
                    parts.append(deps_s)
                call = " ".join(parts)
                return [f"exact {call}"]

        # 2. Existential witness introduction
        if node.witness is not None:
            w = self._render_expr(node.witness, env)
            if self.is_mathlib:
                return [f"refine ⟨{w}, ?_⟩", "ring"]
            return [f"refine ⟨{w}, ?_⟩", "grind"]

        # 3. Explicit rule overrides
        if node.rule == "decide":
            return ["decide"]
        if node.rule == "omega":
            return ["omega"]
        if node.rule == "norm_num":
            return ["norm_num"] if self.is_mathlib else ["decide"]
        if node.rule == "simp":
            return ["simp"]
        if node.rule == "exact" and len(node.deps) == 1:
            return [f"exact {node.deps[0]}"]
        if node.rule in {"ring", "ring_nf"}:
            return ["ring"] if self.is_mathlib else ["grind"]
        if node.rule in {"linarith", "nlinarith"}:
            return [node.rule] if self.is_mathlib else ["grind"]
        if node.rule == "field_simp":
            # `<;>` (not `;`): `field_simp` may already close the goal, in which case
            # `; ring` fails with "No goals to be solved" (  fix).
            return ["field_simp <;> ring"] if self.is_mathlib else ["grind"]
        if node.rule == "positivity":
            if self.is_mathlib:
                return ["positivity"]
            if node.goal_class == "sq_nonneg":
                return self._tactic_for_sq_nonneg(node.prop, env)
            return ["grind"]

        # 4. Mathlib domain-guided tactic dispatch (derived from AST structure, not benchmark names!)
        if self.is_mathlib:
            return self._select_mathlib_tactic(node, env)

        # 5. Core (`lean-core`) goal-class dispatch
        gc = node.goal_class
        if gc == "sq_nonneg":
            if node.deps:
                return ["grind"]
            return self._tactic_for_sq_nonneg(node.prop, env)
        if gc == "linear_nat_int":
            return ["omega"]
        if gc == "poly_eq":
            return ["grind"]
        if gc == "field_div":
            return ["grind"]
        if gc == "matrix_id":
            return self._tactic_for_matrix(env)
        if gc == "fin_sum":
            return ["simp [Morph.finSumNat] <;> grind"]
        if gc == "logic_prop":
            return ["grind"]
        if gc == "ordered_ring_ineq":
            if isinstance(node.prop, Compare) and node.prop.op == "le":
                if (
                    isinstance(node.prop.left, IntLit)
                    and node.prop.left.value == 0
                    and isinstance(node.prop.right, BinOp)
                    and node.prop.right.op == "mul"
                ):
                    if self.ir.uses_real and len(node.deps) >= 2:
                        return [f"exact Morph.mul_nonneg_of_nonneg {node.deps[0]} {node.deps[1]}"]
                    if node.prop.right.left == node.prop.right.right:
                        base = self._render_expr(node.prop.right.left, env)
                        if self.ir.uses_real or self._expr_needs_rat_hint(node.prop.right, env):
                            return [f"exact Morph.mul_self_nonneg ({base})"]
            return ["grind"]
        return ["grind"]

    def _select_mathlib_tactic(self, node: HaveNode, env: dict[str, MathType]) -> list[str]:
        """Generic Mathlib tactic selection driven strictly by proposition structure & AST tags."""
        assert node.prop is not None
        tags: set[str] = set()
        _walk_prop_tags(node.prop, tags)
        has_complex = any(ty == COMPLEX for ty in env.values()) or "fn:conj" in tags
        has_matrix = any(isinstance(ty, (MatrixType, Mat2Type)) for ty in env.values())
        has_linear_map = any(isinstance(ty, LinearMapType) for ty in env.values())
        has_group_hom = any(isinstance(ty, GroupHomType) for ty in env.values())
        has_op = any(isinstance(ty, BoundedLinearMapType) for ty in env.values())
        has_measure = any(isinstance(ty, MeasureType) for ty in env.values())
        has_subspace = any(isinstance(ty, SubspaceType) for ty in env.values())

        # Predicate goals: continuity, limits, modular congruences, measure/set predicates
        if isinstance(node.prop, PredicateProp):
            if node.prop.pred == "continuous":
                deps = " ".join(node.deps)
                return [f"fun_prop" if not deps else f"first | exact Continuous.add {deps} | exact Continuous.mul {deps} | fun_prop"]
            if node.prop.pred == "tendsto_at_top":
                if len(node.deps) == 2:
                    return [
                        f"first | exact Filter.Tendsto.add {node.deps[0]} {node.deps[1]} | exact Filter.Tendsto.mul {node.deps[0]} {node.deps[1]} | exact (Filter.Tendsto.const_mul _ {node.deps[0]}).add {node.deps[1]}"
                    ]
                if len(node.deps) == 1:
                    return [f"exact Filter.Tendsto.const_mul _ {node.deps[0]}"]
                return ["filter_upwards"]
            if node.prop.pred == "pos_semidef":
                return ["exact Matrix.posSemidef_conjTranspose_mul_self _"]
            if node.prop.pred == "congr_mod":
                if len(node.deps) == 2:
                    return [f"first | exact Int.ModEq.add {node.deps[0]} {node.deps[1]} | exact Int.ModEq.mul {node.deps[0]} {node.deps[1]}"]
                if len(node.deps) == 1:
                    return [f"exact Int.ModEq.pow _ {node.deps[0]}"]
                return ["rfl"]
            if node.prop.pred == "mem" and has_subspace:
                return ["exact Submodule.starProjection_apply_mem _ _"]

        # Measure-theoretic inequalities
        if has_measure and isinstance(node.prop, Compare) and node.prop.op == "le":
            if node.deps:
                return [f"exact MeasureTheory.measure_mono {node.deps[0]}"]
            return ["exact MeasureTheory.measure_union_le _ _"]

        # Orthogonal projection properties
        if has_subspace and "fn:proj" in tags:
            if "fn:inner" in tags:
                return ["simpa using Submodule.starProjection_isSymmetric _ _ _"]
            if "fn:norm" in tags:
                return ["exact Submodule.norm_starProjection_apply _ _"]
            return ["first | abel | simp [Submodule.starProjection_eq_self_iff, Submodule.starProjection_apply_mem]"]

        # Operator norm inequalities
        if has_op and "fn:op_norm" in tags:
            if "fn:comp" in tags:
                return ["exact ContinuousLinearMap.opNorm_comp_le _ _"]
            return ["first | exact ContinuousLinearMap.le_opNorm _ _ | exact norm_add_le _ _"]

        # Norm estimates & Hilbert-space parallelogram law
        if "fn:norm" in tags and "fn:inner" not in tags:
            if "fn:abs" in tags:
                return ["exact abs_norm_sub_norm_le _ _"]
            if isinstance(node.prop, Compare) and node.prop.op == "eq":
                return ["simpa [mul_add] using parallelogram_law_with_norm ℝ _ _"]
            if isinstance(node.prop, Compare) and node.prop.op == "le":
                return ["exact norm_add_le _ _"]

        # Inner product & Cauchy-Schwarz & symmetric spectral identities
        if "fn:inner" in tags:
            if "fn:abs" in tags and "fn:norm" in tags:
                return ["exact abs_real_inner_le_norm _ _"]
            if isinstance(node.prop, Compare) and node.prop.op == "eq":
                if any(isinstance(ty, LinearMapType) for ty in env.values()):
                    if node.deps:
                        d0 = node.deps[0]
                        rest = ", ".join(node.deps[1:]) if len(node.deps) > 1 else ""
                        simp_args = ", ".join(
                            x for x in [rest, "real_inner_smul_left", "real_inner_smul_right", "inner_add_left", "inner_add_right"] if x
                        )
                        return [
                            f"first | exact {d0} _ _ | (simpa [{simp_args}] using {d0}) | (rcases lt_or_gt_of_ne {node.deps[-1]} with _ | _ <;> nlinarith) | linarith"
                        ]
                    return ["simp [real_inner_comm, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]"]
                return ["simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm] <;> ring"]
            if isinstance(node.prop, Compare) and node.prop.op == "le":
                return ["exact real_inner_le_norm _ _"]

        # Complex arithmetic
        if has_complex:
            if "fn:norm_sq" in tags and "fn:conj" in tags:
                return ["exact Complex.mul_conj _"]
            return [
                "apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring"
            ]

        # Matrix identities
        if has_matrix:
            if "fn:det" in tags:
                return ["simp [Matrix.det_mul, Matrix.det_transpose]"]
            if "fn:trace" in tags:
                return ["first | exact Matrix.trace_mul_comm _ _ | simp [Matrix.trace_add, Matrix.trace_transpose]"]
            return ["simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]"]

        # Linear maps
        if has_linear_map and isinstance(node.prop, Compare) and node.prop.op == "eq":
            return ["simp [map_add, map_smul]"]

        # Group homomorphisms
        if has_group_hom and isinstance(node.prop, Compare) and node.prop.op == "eq":
            return ["simp [map_mul, map_one, map_inv, mul_assoc]"]

        # Finite sum bounds & identities
        if "finsum_range" in tags or "finsum" in tags:
            if isinstance(node.prop, Compare) and node.prop.op == "le":
                return [
                    "have hcard := Finset.sum_le_card_nsmul (Finset.range _) _ _ (by intro i hi; simp [Finset.mem_range] at hi; exact "
                    + (f"{node.deps[0]} i hi" if node.deps else "le_rfl")
                    + ")",
                    "simpa [Finset.card_range, nsmul_eq_mul] using hcard",
                ]
            return ["simp [Finset.sum_range_succ, Finset.sum_add_distrib] <;> ring"]

        # Standard Mathlib algebraic/arithmetic goal classes
        gc = node.goal_class
        if gc == "sq_nonneg":
            return ["positivity"]
        if isinstance(node.prop, Compare) and (
            (
                node.prop.op == "le"
                and isinstance(node.prop.left, IntLit)
                and node.prop.left.value == 0
                and isinstance(node.prop.right, CallExpr)
                and node.prop.right.func == "abs"
            )
            or (
                node.prop.op == "ge"
                and isinstance(node.prop.right, IntLit)
                and node.prop.right.value == 0
                and isinstance(node.prop.left, CallExpr)
                and node.prop.left.func == "abs"
            )
        ):
            return ["positivity"]
        if gc == "linear_nat_int":
            return ["omega"]
        if gc == "poly_eq":
            return ["ring"]
        if gc == "field_div":
            # `<;>` tolerates `field_simp` already closing the goal ( fix).
            return ["field_simp <;> ring"]
        if gc == "ordered_ring_ineq":
            return ["nlinarith"]
        if gc == "logic_prop":
            return ["tauto"]
        return ["nlinarith"]

    def _tactic_for_sq_nonneg(self, prop: PropExpr, env: dict[str, MathType]) -> list[str]:
        assert isinstance(prop, Compare) and isinstance(prop.right, BinOp)
        base = self._render_expr(prop.right.left, env)
        if self.ir.uses_real or self._expr_needs_rat_hint(prop.right.left, env):
            return [f"exact Morph.sq_nonneg ({base})"]
        return [f"exact Morph.int_sq_nonneg ({base})"]

    def _tactic_for_matrix(self, env: dict[str, MathType]) -> list[str]:
        mat_vars = [name for name, ty in env.items() if isinstance(ty, Mat2Type)]
        tactics: list[str] = []
        for mv in mat_vars:
            tactics.append(f"cases {mv}")
        tactics.append(
            "simp only [Morph.Mat2.mul_def, Morph.Mat2.add_def, Morph.Mat2.det, Morph.Mat2.trace, Morph.Mat2.transpose, Morph.Mat2.mul, Morph.Mat2.add, Morph.Mat2.sub]"
        )
        # `try` guards against the entrywise `simp` pass already closing the
        # goal (e.g. `transpose (transpose A) = A`); a genuinely unproven
        # goal still leaves unsolved goals and fails verification.
        tactics.append("try grind")
        return tactics

    def _emit_nodes(
        self,
        nodes: list[IRNode],
        env: dict[str, MathType],
        indent: str,
        target_goal: PropExpr | None = None,
    ) -> str | None:
        last_proved_name: str | None = None
        local_env = dict(env)

        for idx, node in enumerate(nodes):
            is_last = idx == len(nodes) - 1
            if isinstance(node, LetVarNode):
                assert node.expr is not None
                ty_ann = f" : {self._render_type(node.ty)}" if node.ty else ""
                expr_s = self._render_expr(node.expr, local_env)
                self._emit(
                    f"{indent}let {node.var_name}{ty_ann} := {expr_s}",
                    ir_node_id=node.node_id,
                    role="let",
                    span=node.span,
                    description=f"let {node.var_name}",
                )
                if node.ty is not None:
                    local_env[node.var_name] = node.ty

            elif isinstance(node, AssumeNode):
                assert node.prop is not None
                tac = "nlinarith" if self.is_mathlib else "grind"
                self._emit(
                    f"{indent}have {node.proof_name} : {self._render_prop(node.prop, local_env)} := by {tac}",
                    ir_node_id=node.node_id,
                    role="assume",
                    span=node.span,
                )

            elif isinstance(node, HaveNode):
                assert node.prop is not None
                prop_s = self._render_prop(node.prop, local_env)
                tactics = self._select_tactic(node, local_env)
                tac_block = "\n".join(f"{indent}  {t}" for t in tactics)
                body_line = f"{indent}have {node.proof_name} : {prop_s} := by\n{tac_block}"
                self._emit(
                    body_line,
                    ir_node_id=node.node_id,
                    role="have",
                    span=node.span,
                    description=f"have {node.proof_name} : {format_prop(node.prop)}",
                )
                if target_goal is not None and normalize_prop(node.prop) == normalize_prop(target_goal):
                    last_proved_name = node.proof_name

            elif isinstance(node, CertifyNode):
                assert node.prop is not None
                prop_s = self._render_prop(node.prop, local_env)
                self._emit(
                    f"{indent}have {node.proof_name} : {prop_s} := by\n{indent}  decide",
                    ir_node_id=node.node_id,
                    role="certify",
                    span=node.span,
                    description=f"exact computational certificate: {format_prop(node.prop)}",
                )
                if target_goal is not None and normalize_prop(node.prop) == normalize_prop(target_goal):
                    last_proved_name = node.proof_name

            elif isinstance(node, ContradictionNode):
                tac = "linarith" if self.is_mathlib else "grind"
                self._emit(
                    f"{indent}exfalso\n{indent}{tac}",
                    ir_node_id=node.node_id,
                    role="contradiction",
                    span=node.span,
                    description="contradiction elimination",
                )
                return "__CLOSED__"

            elif isinstance(node, CaseSplitNode):
                assert node.condition is not None
                cond_s = self._render_prop(node.condition, local_env)
                branch_goal = node.goal or target_goal
                if is_last and (branch_goal is None or (target_goal is not None and normalize_prop(branch_goal) == normalize_prop(target_goal))):
                    self._emit(
                        f"{indent}by_cases {node.pos_name} : {cond_s}",
                        ir_node_id=node.node_id,
                        role="case_split",
                        span=node.span,
                        description=f"case split on {format_prop(node.condition)}",
                    )
                    self._emit(f"{indent}·", ir_node_id=node.node_id, role="case_pos", span=node.span)
                    res_then = self._emit_nodes(node.then_nodes, local_env, indent + "  ", branch_goal)
                    self._close_branch(res_then, branch_goal, local_env, indent + "  ", node.node_id, node.span)

                    self._emit(f"{indent}·", ir_node_id=node.node_id, role="case_neg", span=node.span)
                    if node.neg_name != node.pos_name:
                        self._emit(
                            f"{indent}  have {node.neg_name} : ¬ {cond_s} := {node.pos_name}",
                            ir_node_id=node.node_id,
                            role="case_neg_bind",
                            span=node.span,
                        )
                    res_else = self._emit_nodes(node.else_nodes, local_env, indent + "  ", branch_goal)
                    self._close_branch(res_else, branch_goal, local_env, indent + "  ", node.node_id, node.span)
                    return "__CLOSED__"
                else:
                    assert branch_goal is not None
                    g_s = self._render_prop(branch_goal, local_env)
                    self._emit(
                        f"{indent}have {node.proof_name} : {g_s} := by\n{indent}  by_cases {node.pos_name} : {cond_s}",
                        ir_node_id=node.node_id,
                        role="case_split",
                        span=node.span,
                    )
                    self._emit(f"{indent}  ·", ir_node_id=node.node_id, role="case_pos", span=node.span)
                    res_then = self._emit_nodes(node.then_nodes, local_env, indent + "    ", branch_goal)
                    self._close_branch(res_then, branch_goal, local_env, indent + "    ", node.node_id, node.span)
                    self._emit(f"{indent}  ·", ir_node_id=node.node_id, role="case_neg", span=node.span)
                    if node.neg_name != node.pos_name:
                        self._emit(
                            f"{indent}    have {node.neg_name} : ¬ {cond_s} := {node.pos_name}",
                            ir_node_id=node.node_id,
                            role="case_neg_bind",
                            span=node.span,
                        )
                    res_else = self._emit_nodes(node.else_nodes, local_env, indent + "    ", branch_goal)
                    self._close_branch(res_else, branch_goal, local_env, indent + "    ", node.node_id, node.span)
                    if target_goal is not None and normalize_prop(branch_goal) == normalize_prop(target_goal):
                        last_proved_name = node.proof_name

            elif isinstance(node, InductionNode):
                self._emit(
                    f"{indent}induction {node.target_var} with",
                    ir_node_id=node.node_id,
                    role="induction",
                    span=node.span,
                    description=f"induction on {node.target_var}",
                )
                self._emit(f"{indent}| zero =>", ir_node_id=node.node_id, role="induction_base", span=node.span)
                res_base = self._emit_nodes(node.base_nodes, local_env, indent + "  ", None)
                if res_base != "__CLOSED__":
                    if node.base_nodes and isinstance(node.base_nodes[-1], HaveNode):
                        self._emit(
                            f"{indent}  exact {node.base_nodes[-1].proof_name}",
                            ir_node_id=node.node_id,
                            role="induction_base_close",
                            span=node.span,
                        )
                    else:
                        close_tac = "norm_num" if self.is_mathlib else "simp [Morph.finSumNat] <;> grind"
                        self._emit(
                            f"{indent}  {close_tac}",
                            ir_node_id=node.node_id,
                            role="induction_base_close",
                            span=node.span,
                        )
                self._emit(
                    f"{indent}| succ {node.ind_var} {node.ih_name} =>",
                    ir_node_id=node.node_id,
                    role="induction_step",
                    span=node.span,
                )
                step_env = dict(local_env)
                step_env[node.ind_var] = NAT
                res_step = self._emit_nodes(node.step_nodes, step_env, indent + "  ", None)
                if res_step != "__CLOSED__":
                    if node.step_nodes and isinstance(node.step_nodes[-1], HaveNode):
                        self._emit(
                            f"{indent}  exact {node.step_nodes[-1].proof_name}",
                            ir_node_id=node.node_id,
                            role="induction_step_close",
                            span=node.span,
                        )
                    else:
                        close_tac = "omega" if self.is_mathlib else "simp [Morph.finSumNat] at * <;> grind"
                        self._emit(
                            f"{indent}  {close_tac}",
                            ir_node_id=node.node_id,
                            role="induction_step_close",
                            span=node.span,
                        )
                return "__CLOSED__"

        return last_proved_name

    def _close_branch(
        self,
        res_name: str | None,
        goal: PropExpr | None,
        env: dict[str, MathType],
        indent: str,
        ir_node_id: str,
        span: SourceSpan | None,
    ) -> None:
        if res_name == "__CLOSED__":
            return
        if res_name is not None:
            self._emit(f"{indent}exact {res_name}", ir_node_id=ir_node_id, role="branch_close", span=span)
        else:
            tac = "nlinarith" if self.is_mathlib else "grind"
            self._emit(f"{indent}{tac}", ir_node_id=ir_node_id, role="branch_close", span=span)

    def _space_binders(self) -> list[str]:
        """Emit polymorphic space & typeclass binders for abstract Mathlib spaces."""
        spaces: dict[str, SpaceType] = {}
        for b in self.ir.binders:
            _collect_space_types(b.ty, spaces)
        params: list[str] = []
        for sp in spaces.values():
            n = sp.name
            if sp.structure_kind == "VectorSpace":
                params.append(f"{{{n} : Type}} [AddCommGroup {n}] [Module ℝ {n}]")
            elif sp.structure_kind == "InnerProductSpace":
                params.append(f"{{{n} : Type}} [NormedAddCommGroup {n}] [InnerProductSpace ℝ {n}]")
            elif sp.structure_kind == "FiniteInnerSpace":
                params.append(
                    f"{{{n} : Type}} [NormedAddCommGroup {n}] [InnerProductSpace ℝ {n}] [FiniteDimensional ℝ {n}]"
                )
            elif sp.structure_kind == "NormedSpace":
                params.append(f"{{{n} : Type}} [NormedAddCommGroup {n}] [NormedSpace ℝ {n}]")
            elif sp.structure_kind == "Group":
                params.append(f"{{{n} : Type}} [Group {n}]")
            elif sp.structure_kind == "CommRing":
                params.append(f"{{{n} : Type}} [CommRing {n}]")
            elif sp.structure_kind == "MeasureSpace":
                params.append(f"{{{n} : Type}} [MeasurableSpace {n}]")
        return params

    def _typeclass_binders(self) -> list[str]:
        """Emit named telescope evidence retained by the reverse decoder."""
        params: list[str] = []
        for constraint in self.ir.typeclass_constraints:
            if constraint.binder_name is None:
                continue
            name = constraint.class_name.split(".")[-1]
            rendered_args = [
                f"({arg})" if " " in arg and not (arg.startswith("(") and arg.endswith(")")) else arg
                for arg in constraint.args
            ]
            class_type = name if not rendered_args else f"{name} {' '.join(rendered_args)}"
            params.append(f"[{constraint.binder_name} : {class_type}]")
        return params

    def _render_typeclass_constraint(self, constraint) -> str:
        # Reverse-decoded instance constraints carry the fully reified Lean
        # domain. Keep that term intact: reducing a class application to its
        # short head/argument list loses projections and dictionary identity
        # (notably for dependent Module.Finite/Algebra/IsLocalRing binders).
        if constraint.exact_type is not None:
            return f"[{constraint.binder_name} : {constraint.exact_type}]"
        name = (
            "Module.Finite"
            if constraint.class_name.endswith(".Module.Finite") or constraint.class_name == "Module.Finite"
            else constraint.class_name.split(".")[-1]
        )
        rendered_args = [
            f"({arg})" if " " in arg and not (arg.startswith("(") and arg.endswith(")")) else arg
            for arg in constraint.args
        ]
        class_type = name if not rendered_args else f"{name} {' '.join(rendered_args)}"
        return f"[{constraint.binder_name} : {class_type}]"

    def _render_binder_info(self, name: str, ty: MathType, binder_info: str) -> str:
        rendered = self._render_type(ty)
        if binder_info == "implicit":
            return f"{{{name} : {rendered}}}"
        if binder_info == "strictImplicit":
            return f"⦃{name} : {rendered}⦄"
        return f"({name} : {rendered})"

    def _ordered_mathlib_binders(self) -> list[str]:
        """Place type/term parameters before exactly the named instances they depend on."""
        if self.ir.telescope_order:
            if len(set(self.ir.telescope_order)) != len(self.ir.telescope_order):
                raise ValueError("Mathlib telescope contains a duplicate local binder identity")
            binders = {binder.name: binder for binder in self.ir.binders}
            assumptions = {assumption.name: assumption for assumption in self.ir.assumptions}
            if len(binders) != len(self.ir.binders) or len(assumptions) != len(self.ir.assumptions):
                raise ValueError("Mathlib telescope contains a duplicate local declaration identity")
            named_constraints = [
                constraint for constraint in self.ir.typeclass_constraints
                if constraint.binder_name is not None
            ]
            if len(named_constraints) != len(self.ir.typeclass_constraints):
                raise ValueError("ordered Mathlib telescope contains an instance without a dictionary identity")
            constraint_names = [constraint.binder_name for constraint in named_constraints]
            if len(set(constraint_names)) != len(constraint_names):
                raise ValueError("Mathlib telescope contains a duplicate dictionary identity")
            constraints = {
                constraint.binder_name: constraint
                for constraint in named_constraints
            }
            local_names = [*binders, *assumptions, *constraints]
            if len(set(local_names)) != len(local_names):
                raise ValueError("Mathlib telescope contains a duplicate local identity")
            missing_locals = set(local_names) - set(self.ir.telescope_order)
            if missing_locals:
                raise ValueError(
                    "Mathlib telescope omits local declarations: "
                    + ", ".join(sorted(missing_locals))
                )
            positions = {name: index for index, name in enumerate(self.ir.telescope_order)}
            for name in self.ir.telescope_order:
                categories = int(name in binders) + int(name in assumptions) + int(name in constraints)
                if categories != 1:
                    raise ValueError(f"telescope identity `{name}` is missing or collides across local declarations")
            for constraint in named_constraints:
                binder_name = constraint.binder_name
                assert binder_name is not None
                if binder_name not in positions:
                    raise ValueError(f"typeclass dictionary `{binder_name}` is absent from telescope")
                position = positions[binder_name]
                for dependency in constraint.local_dependencies:
                    if dependency not in positions or positions[dependency] >= position:
                        raise ValueError(
                            f"dictionary `{binder_name}` depends on `{dependency}` outside its prior scope"
                        )
            rendered: list[str] = []
            for name in self.ir.telescope_order:
                if name in binders:
                    binder = binders[name]
                    rendered.append(self._render_binder_info(name, binder.ty, binder.binder_info))
                elif name in assumptions:
                    assumption = assumptions[name]
                    prop_s = self._render_prop(assumption.prop, self.var_types)
                    if assumption.binder_info == "implicit":
                        rendered.append(f"{{{name} : {prop_s}}}")
                    elif assumption.binder_info == "strictImplicit":
                        rendered.append(f"⦃{name} : {prop_s}⦄")
                    else:
                        rendered.append(f"({name} : {prop_s})")
                elif name in constraints:
                    rendered.append(self._render_typeclass_constraint(constraints[name]))
                else:
                    raise ValueError(f"telescope order references unknown binder `{name}`")
            return rendered
        # Named dictionary binders are only needed when a typed cardinality node
        # emits an explicit projection/application. Preserve the long-standing
        # binder path for every other Mathlib declaration; reordering inferred
        # geometric/analysis parameters can change instance synthesis.
        if not self._has_explicit_typed_cardinality_evidence():
            return []
        type_params = [
            binder for binder in self.ir.binders
            if isinstance(binder.ty, UniverseType)
            or (
                isinstance(binder.ty, SpaceType)
                and binder.ty.name == "Type"
                and binder.ty.structure_kind == "Type"
            )
        ]
        terms = [binder for binder in self.ir.binders if binder not in type_params]
        instance_dependencies = {
            token
            for constraint in self.ir.typeclass_constraints
            if constraint.binder_name is not None
            for arg in constraint.args
            for token in re.findall(r"[A-Za-z_][A-Za-z_0-9']*", arg)
        }
        before_instances = [binder for binder in terms if binder.name in instance_dependencies]
        after_instances = [binder for binder in terms if binder.name not in instance_dependencies]

        def render_binder(binder: TypedBinder) -> str:
            if binder in type_params:
                return f"{{{binder.name} : {self._render_type(binder.ty)}}}"
            return f"({binder.name} : {self._render_type(binder.ty)})"

        params = [render_binder(binder) for binder in type_params]
        params.extend(render_binder(binder) for binder in before_instances)
        params.extend(self._typeclass_binders())
        params.extend(render_binder(binder) for binder in after_instances)
        return params

    def _has_explicit_typed_cardinality_evidence(self) -> bool:
        from ..ast_nodes import FintypeCardExpr, NatCardExpr
        from ..types import FinsuppType, ModuleFinrank

        def typed_type(ty: Any) -> bool:
            if isinstance(ty, (FinsuppType, ModuleFinrank)):
                return True
            if isinstance(ty, FinsuppType):
                return typed_type(ty.index_type) or typed_type(ty.value_type)
            return False

        def walk(value: Any) -> bool:
            if isinstance(value, FintypeCardExpr):
                return value.instance_binder is not None
            if isinstance(value, NatCardExpr):
                return typed_type(value.arg_type)
            if isinstance(value, (list, tuple)):
                return any(walk(item) for item in value)
            if hasattr(value, "__dict__"):
                return any(walk(item) for item in vars(value).values())
            return False

        return (
            walk(self.ir.conclusion)
            or walk(self.ir.assumptions)
            or walk(self.ir.nodes)
        )

    def _add_theorem_module_imports(self, imports: list[str]) -> list[str]:
        """: ensure the module providing each environment-resolved theorem
        reference (`By theorem <name>`) is imported by the generated file.

        Never fabricates module names: only registry-resolved entries (statically
        registered or live-environment-verified) contribute, and only safe import
        tokens are appended.
        """
        safe = re.compile(r"^[A-Za-z][A-Za-z0-9_.]*$")

        def walk(nodes: list) -> None:
            for n in nodes:
                ref = getattr(n, "theorem_ref", None)
                if ref:
                    entry = self.registry.resolve(ref)
                    if entry is not None and entry.module and safe.match(entry.module):
                        if entry.module not in imports:
                            imports.append(entry.module)
                for attr in ("then_nodes", "else_nodes", "base_nodes", "step_nodes"):
                    children = getattr(n, attr, None)
                    if children:
                        walk(children)

        walk(self.ir.nodes)
        return imports

    def _statement_universe_parameters(self) -> tuple[str, ...]:
        found: list[str] = []
        ignored = {"max", "imax", "Type", "Sort", "Prop"}

        def add_level(level: str) -> None:
            for name in re.findall(r"[A-Za-z_][A-Za-z_0-9']*", level):
                if name not in ignored and name not in found:
                    found.append(name)

        def visit(value: Any) -> None:
            if isinstance(value, UniverseType):
                add_level(value.lean_type)
            elif isinstance(value, LeanTypeExpr):
                for level in re.findall(r"\.\{([^}]*)\}", value.lean_expression):
                    add_level(level)
                for level in re.findall(r"\b(?:Type|Sort)\s*\(?\s*([A-Za-z_][A-Za-z_0-9']*)", value.lean_expression):
                    add_level(level)
            elif isinstance(value, LeanExprSyntaxNode):
                for level in value.levels:
                    add_level(level)
                for child in value.children:
                    visit(child)
            elif isinstance(value, dict):
                for item in value.values():
                    visit(item)
            elif isinstance(value, (list, tuple)):
                for item in value:
                    visit(item)
            elif hasattr(value, "__dict__"):
                for key, item in vars(value).items():
                    if key != "span":
                        visit(item)

        visit(self.ir)
        return tuple(found)

    def emit(self) -> EmittedLean:
        fp = hashlib.sha256(self.source_text.encode("utf-8")).hexdigest()
        stmt_hash = self.ir.canonical_statement_hash()

        self._emit(f"-- source fingerprint: {fp}")
        self._emit(f"-- morph statement hash: {stmt_hash}")
        self._emit(f"-- morph profile: {self.profile}")
        if self.is_mathlib:
            self.selected_imports = select_mathlib_imports(self.ir)
            self.selected_imports = self._add_theorem_module_imports(self.selected_imports)
            for imp in self.selected_imports:
                self._emit(f"import {imp}")
        else:
            self.selected_imports = ["Std", "MorphRuntime", "MorphCertValidator"]
            if self.matrix_bundle is not None and self.matrix_bundle.supported:
                self.selected_imports = [
                    "Std",
                    "MorphRuntime",
                    "MorphCertValidator",
                    "MorphMatrixCert",
                ]
            for imp in self.selected_imports:
                self._emit(f"import {imp}")
        self._emit("")
        self._emit("namespace MorphGenerated")
        self._emit("")

        params: list[str] = []
        if self.is_mathlib:
            if not self.ir.telescope_order:
                params.extend(self._space_binders())
            params.extend(self._ordered_mathlib_binders())
        elif self.ir.uses_real:
            params.append(
                f"{{{self.real_param} : Type}} [Lean.Grind.Field {self.real_param}] "
                f"[LE {self.real_param}] [LT {self.real_param}] "
                f"[Std.IsLinearOrder {self.real_param}] [Std.LawfulOrderLT {self.real_param}] "
                f"[Lean.Grind.OrderedRing {self.real_param}]"
            )

        # An extracted telescope already emitted every local in its original
        # order. Never append `ir.binders` a second time. The cardinality scan
        # remains the fallback for IRs without telescope metadata.
        ordered_or_explicit_cardinality_binders = self.is_mathlib and (
            bool(self.ir.telescope_order)
            or self._has_explicit_typed_cardinality_evidence()
        )
        for b in ([] if ordered_or_explicit_cardinality_binders else self.ir.binders):
            params.append(f"({b.name} : {self._render_type(b.ty)})")
            if self.is_mathlib and isinstance(b.ty, SubspaceType) and b.ty.complete:
                params.append(f"[{b.name}.HasOrthogonalProjection]")
        if not self.ir.telescope_order:
            for a in self.ir.assumptions:
                params.append(f"({a.name} : {self._render_prop(a.prop, self.var_types)})")

        concl_s = self._render_prop(self.ir.conclusion, self.var_types)
        sig_params = " ".join(params)
        statement_type = f"(∀ {sig_params}, {concl_s})" if sig_params else concl_s
        if self.statement_alias_name is not None:
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", self.statement_alias_name):
                raise ValueError("statement alias name is not a safe Lean identifier")
            universe_params = self._statement_universe_parameters()
            universe_suffix = ".{" + ", ".join(universe_params) + "}" if universe_params else ""
            self._emit(
                f"def {self.statement_alias_name}{universe_suffix} : Prop := {statement_type}",
                ir_node_id="statement_refinement_alias",
                role="statement_refinement_alias",
                description="unproved proposition alias used only for exact Lean statement comparison",
            )
        if sig_params:
            header = f"theorem {self.ir.theorem_name} {sig_params} : {concl_s} := by"
        else:
            header = f"theorem {self.ir.theorem_name} : {concl_s} := by"

        self._emit(
            header,
            ir_node_id="theorem_signature",
            role="signature",
            span=self.ir.span,
            description=f"theorem {self.ir.theorem_name}",
        )

        if self.verified_proof_term is not None:
            self._emit(
                f"  exact {self.verified_proof_term}",
                ir_node_id="kernel_reconstructed_proof",
                role="kernel_reconstructed_proof",
                description="exact extracted proof term replayed through a verified local certificate",
            )
            res = "__CLOSED__"
        else:
            res = self._emit_nodes(self.ir.nodes, self.var_types, indent="  ", target_goal=self.ir.conclusion)

        if res != "__CLOSED__":
            if res is None:
                for a in reversed(self.ir.assumptions):
                    if a.prop == self.ir.conclusion:
                        res = a.name
                        break
            if res is not None:
                self._emit(
                    f"  exact {res}",
                    ir_node_id="conclusion",
                    role="conclusion",
                    span=self.ir.span,
                    description="close theorem goal from final proof value",
                )
            else:
                close_tacs = self._select_closing_tactics(self.ir.conclusion)
                for tac in close_tacs:
                    self._emit(
                        f"  {tac}",
                        ir_node_id="conclusion",
                        role="conclusion",
                        span=self.ir.span,
                        description=f"close theorem goal: {format_prop(self.ir.conclusion)}",
                    )

        self._emit("")
        self._emit(f"#check @{self.ir.theorem_name}")
        self._emit(f"#print axioms {self.ir.theorem_name}")

        # Emit kernel-checked Translation Certificate (`Morph.Cert.validateStmtCert_sound`)
        if self.cert_bundle is not None and self.cert_bundle.supported and not self.is_mathlib:
            self._emit("")
            self._emit(f"def {self.ir.theorem_name}_src_spec : Morph.Cert.SourceProp :=")
            self._emit(f"  {self.cert_bundle.src_lean}")
            self._emit(f"def {self.ir.theorem_name}_tgt_spec : Morph.Cert.TargetProp :=")
            self._emit(f"  {self.cert_bundle.tgt_lean}")
            self._emit(f"def {self.ir.theorem_name}_cert : Morph.Cert.StmtCert :=")
            self._emit(f"  {self.cert_bundle.cert_lean}")
            self._emit(
                f"theorem {self.ir.theorem_name}_cert_valid : "
                f"Morph.Cert.validateStmtCert {self.ir.theorem_name}_src_spec "
                f"{self.ir.theorem_name}_tgt_spec {self.ir.theorem_name}_cert = true := by"
            )
            self._emit("  decide")
            self._emit(
                f"theorem {self.ir.theorem_name}_sem_equiv : "
                f"Morph.Cert.SemanticallyEquivalent {self.ir.theorem_name}_src_spec "
                f"{self.ir.theorem_name}_tgt_spec :="
            )
            self._emit(
                f"  Morph.Cert.validateStmtCert_sound _ _ _ {self.ir.theorem_name}_cert_valid"
            )

        # Emit kernel-checked matrix translation certificate
        # (`Morph.MatCert.validateMatStmtCert_sound` against an independent
        # compositional denotational model of exact 2x2 matrices)
        if self.matrix_bundle is not None and self.matrix_bundle.supported and not self.is_mathlib:
            self._emit("")
            self._emit(
                f"def {self.ir.theorem_name}_mat_src : Morph.MatCert.MatProp {self.matrix_bundle.elem_lean} :="
            )
            self._emit(f"  {self.matrix_bundle.src_lean}")
            self._emit(
                f"def {self.ir.theorem_name}_mat_tgt : Morph.MatCert.MatProp {self.matrix_bundle.elem_lean} :="
            )
            self._emit(f"  {self.matrix_bundle.tgt_lean}")
            self._emit(f"def {self.ir.theorem_name}_mat_cert : Morph.MatCert.MatStmtCert :=")
            self._emit(f"  {self.matrix_bundle.cert_lean}")
            self._emit(
                f"theorem {self.ir.theorem_name}_mat_cert_valid : "
                f"Morph.MatCert.validateMatStmtCert {self.ir.theorem_name}_mat_src "
                f"{self.ir.theorem_name}_mat_tgt {self.ir.theorem_name}_mat_cert = true := by"
            )
            self._emit("  decide")
            self._emit(
                f"theorem {self.ir.theorem_name}_mat_sem_equiv : "
                f"Morph.MatCert.MatSemanticallyEquivalent {self.ir.theorem_name}_mat_src "
                f"{self.ir.theorem_name}_mat_tgt :="
            )
            self._emit(
                f"  Morph.MatCert.validateMatStmtCert_sound _ _ _ {self.ir.theorem_name}_mat_cert_valid"
            )

        # Emit kernel-checked independent `P_oracle ↔ Q_emitted` statement equivalence theorem
        if self.oracle_statement is not None:
            emitted_closed = self._render_prop(self.ir.closed_statement(), self.var_types)
            iff_prefix = ""
            if self.is_mathlib:
                sp = self._space_binders()
                if sp:
                    iff_prefix = " " + " ".join(sp)
            elif self.ir.uses_real:
                iff_prefix = (
                    f" {{{self.real_param} : Type}} [Lean.Grind.Field {self.real_param}] "
                    f"[LE {self.real_param}] [LT {self.real_param}] "
                    f"[Std.IsLinearOrder {self.real_param}] [Std.LawfulOrderLT {self.real_param}] "
                    f"[Lean.Grind.OrderedRing {self.real_param}]"
                )
            self._emit("")
            self._emit(
                f"theorem {self.ir.theorem_name}_stmt_iff{iff_prefix} : "
                f"({self.oracle_statement}) ↔ ({emitted_closed}) := by"
            )
            self._emit("  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)")

        self._emit("")
        self._emit("end MorphGenerated")
        self._emit("")

        code = "\n".join(self.lines)
        return EmittedLean(
            code=code,
            source_map=self.source_map,
            theorem_name=self.ir.theorem_name,
            profile=self.profile,
            fingerprint=fp,
            imports=tuple(self.selected_imports),
            statement_type=statement_type,
        )

    def _select_closing_tactics(self, prop: PropExpr) -> list[str]:
        if self.is_mathlib:
            dummy = HaveNode(node_id="close", scope_id=0, proof_name="_close", prop=prop, rule="auto")
            return self._select_mathlib_tactic(dummy, self.var_types)
        if isinstance(prop, Compare):
            if any(isinstance(ty, Mat2Type) for ty in self.var_types.values()):
                return self._tactic_for_matrix(self.var_types)
            if (
                prop.op == "le"
                and isinstance(prop.left, IntLit)
                and prop.left.value == 0
                and isinstance(prop.right, BinOp)
                and prop.right.op == "pow"
                and isinstance(prop.right.right, IntLit)
                and prop.right.right.value == 2
            ):
                return self._tactic_for_sq_nonneg(prop, self.var_types)
        return ["grind"]


def emit_lean(
    ir: ProofIR,
    registry: TheoremRegistry,
    source_text: str = "",
    cert_bundle=None,
    matrix_bundle=None,
    oracle_statement: str | None = None,
    verified_proof_term: str | None = None,
    statement_alias_name: str | None = None,
) -> EmittedLean:
    """Emit standard Lean 4 source code and a line-level `SourceMap` from `ProofIR`."""
    return _LeanEmitter(
        ir,
        registry,
        source_text=source_text,
        cert_bundle=cert_bundle,
        matrix_bundle=matrix_bundle,
        oracle_statement=oracle_statement,
        verified_proof_term=verified_proof_term,
        statement_alias_name=statement_alias_name,
    ).emit()
