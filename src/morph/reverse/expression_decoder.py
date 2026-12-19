"""Reverse Mathematical Semantics `D_Lean : Lean.Expr -> MORPH Semantic IR`.

Decodes actual elaborated Lean 4 `Lean.Expr` JSON trees (extracted from `Lean.Environment`)
directly into MORPH's shared `ast_nodes.py` (`Expr`, `PropExpr`, `Binder`, `Assumption`,
`TheoremAST`) and `types.py` (`MathType`).

Preserves critical mathematical distinctions:
- Explicit binders vs implicit type parameters vs typeclass assumptions (`TypeclassConstraint`)
- `Nat` truncated subtraction vs `Int`/`Rat`/`Real` subtraction (flags `NAT_TRUNCATED_SUBTRACTION`)
- `Int` Euclidean division vs field division (flags `INT_TRUNCATED_DIVISION`)
- Partial mathematical division vs Lean's totalized `x / 0 = 0` (flags `PARTIAL_DIVISION_UNGUARDED`)
- Propositions (`Prop`) vs Booleans (`Bool`)
- Unsupported Lean constructs remain explicit opaque terms (`opaque_terms`), NEVER silently approximated.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field, replace
from typing import Any

from ..ast_nodes import (
    Assumption,
    BinOp,
    Binder,
    BoolLit,
    CallExpr,
    Compare,
    Expr,
    FinSumExpr,
    FintypeCardExpr,
    IdealSpanExpr,
    InSet,
    IntLit,
    LinearMapRTensorExpr,
    LeanExprSyntax,
    LeanExprSyntaxNode,
    LambdaExpr,
    LeanPropSyntax,
    LogicOp,
    NatCardExpr,
    TensorProductTmulExpr,
    TypedMapApplicationExpr,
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
    format_expr,
    format_prop,
)
from ..ir import TypeclassConstraint
from ..types import (
    BOOL,
    BoundedLinearMapType,
    COMPLEX,
    ENNREAL,
    FinIndexType,
    FinsuppType,
    FnType,
    GroupHomType,
    INT,
    LinearMapType,
    LeanTypeExpr,
    Mat2Type,
    MathType,
    MatrixType,
    MeasureType,
    NAT,
    PROP,
    RAT,
    REAL,
    SetType,
    SpaceType,
    SubspaceType,
    UnknownType,
    UniverseType,
    ZModType,
)
from .lean_environment import ExtractedDeclaration


@dataclass
class DecodedStatement:
    """Result of reverse semantic interpretation `D_Lean` on an elaborated Lean theorem type."""

    theorem_name: str
    binders: list[Binder] = field(default_factory=list)
    telescope_arguments: list[str] = field(default_factory=list)
    telescope_binder_info: dict[str, str] = field(default_factory=dict)
    type_params: list[tuple[str, str]] = field(default_factory=list)  # e.g. (R, "Type")
    typeclass_constraints: list[TypeclassConstraint] = field(default_factory=list)
    assumptions: list[Assumption] = field(default_factory=list)
    conclusion: PropExpr | None = None
    opaque_terms: list[str] = field(default_factory=list)
    structured_syntax_terms: list[str] = field(default_factory=list)
    semantic_hazards: list[str] = field(default_factory=list)
    cert_fragment_supported: bool = False
    theorem_ast: TheoremAST | None = None

    @property
    def fully_decoded(self) -> bool:
        return self.conclusion is not None and len(self.opaque_terms) == 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem_name": self.theorem_name,
            "fully_decoded": self.fully_decoded,
            "cert_fragment_supported": self.cert_fragment_supported,
            "type_params": [{"name": n, "sort": s} for n, s in self.type_params],
            "typeclass_constraints": [c.to_dict() for c in self.typeclass_constraints],
            "binders": [{"name": b.name, "type": b.ty.render_ir()} for b in self.binders],
            "telescope_arguments": list(self.telescope_arguments),
            "telescope_binder_info": dict(self.telescope_binder_info),
            "assumptions": [{"name": a.name, "prop": format_prop(a.prop)} for a in self.assumptions],
            "conclusion": format_prop(self.conclusion) if self.conclusion else None,
            "opaque_terms": list(self.opaque_terms),
            "structured_syntax_terms": list(self.structured_syntax_terms),
            "semantic_hazards": list(self.semantic_hazards),
        }


# Known Lean typeclass heads (explicitly preserved as `TypeclassConstraint`)
_KNOWN_TYPECLASS_PREFIXES = (
    "Semiring", "CommSemiring", "Ring", "CommRing", "Field", "DivisionRing",
    "LinearOrder", "PartialOrder", "Preorder", "StrictOrdered", "Ordered",
    "AddCommMagma", "AddCommSemigroup", "AddCommMonoid", "AddCommGroup", "AddGroup", "AddMonoid",
    "CommMagma", "CommSemigroup", "CommMonoid", "CommGroup", "Group", "Monoid", "Semigroup",
    "Module", "NormedAddCommGroup", "NormedSpace", "InnerProductSpace", "CompleteSpace",
    "FiniteDimensional", "TopologicalSpace", "MetricSpace", "MeasurableSpace",
    "Fintype", "DecidableEq", "Decidable", "Nontrivial", "NoZeroDivisors",
    "PosMulMono", "AddLeftMono", "AddRightMono", "ExistsAddOfLE", "IsStrictOrderedRing",
    "IsOrderedRing", "IsOrderedAddMonoid", "CharZero", "NeZero", "Fact",
    "LinearOrdered", "EuclideanDomain", "UniqueFactorizationMonoid", "IsDomain",
)

_SCALAR_CONST_MAP: dict[str, MathType] = {
    "Nat": NAT,
    "Int": INT,
    "Rat": RAT,
    "Real": REAL,
    "Complex": COMPLEX,
    "ENNReal": ENNREAL,
    "Bool": BOOL,
    "Prop": PROP,
}


def _clean_binder_name(name: str, fallback: str, used: set[str]) -> str:
    base = name.split(".")[-1] if name else fallback
    if (
        not re.fullmatch(r"(?:[^\W\d]|_)[\w']*", base, flags=re.UNICODE)
        or base in ("_", "x✝", "a✝", "inst")
        or "✝" in base
    ):
        base = fallback
    cand = base
    idx = 1
    while cand in used:
        cand = f"{base}_{idx}"
        idx += 1
    used.add(cand)
    return cand


def _head_const(node: dict[str, Any] | None) -> str | None:
    if not isinstance(node, dict):
        return None
    k = node.get("k")
    if k == "const":
        return str(node.get("n", ""))
    if k == "app":
        return _head_const(node.get("fn"))
    return None


def _resolved_expr_key(node: dict[str, Any] | None, ctx: list[str]) -> tuple[Any, ...] | None:
    """Structural key for an elaborated term, resolving de Bruijn variables in `ctx`."""
    if not isinstance(node, dict):
        return None
    kind = node.get("k")
    if kind == "bvar":
        idx = int(node.get("i", 0))
        return ("var", ctx[idx]) if 0 <= idx < len(ctx) else None
    if kind == "const":
        return ("const", str(node.get("n", "")), json.dumps(node.get("ls", []), sort_keys=True))
    if kind == "app":
        fn = _resolved_expr_key(node.get("fn"), ctx)
        args = tuple(_resolved_expr_key(a, ctx) for a in node.get("args", []))
        if fn is None or any(a is None for a in args):
            return None
        return ("app", fn, *args)
    if kind in ("sort", "nat"):
        return (kind, node.get("v"))
    return None


def _render_lean_expr_term(node: dict[str, Any] | None, ctx: list[str]) -> str | None:
    """Render an elaborated subterm with explicit application arguments intact."""
    if not isinstance(node, dict):
        return None
    kind = node.get("k")
    if kind == "bvar":
        idx = int(node.get("i", 0))
        return ctx[idx] if 0 <= idx < len(ctx) else None
    if kind == "const":
        return str(node.get("n", ""))
    if kind == "nat":
        return str(int(node.get("v", 0)))
    if kind == "sort":
        return "Type"
    if kind == "app":
        head = _head_const(node)
        if not head:
            return None
        rendered = [_render_lean_expr_term(arg, ctx) for arg in node.get("args", [])]
        if any(arg is None for arg in rendered):
            return None
        suffix = " " + " ".join(arg for arg in rendered if arg is not None) if rendered else ""
        return f"(@{head}{suffix})"
    return None


def _is_sort_type(node: dict[str, Any] | None) -> bool:
    if not isinstance(node, dict):
        return False
    return node.get("k") == "sort"


def _universe_level_expr(node: dict[str, Any] | None) -> str | None:
    if not isinstance(node, dict):
        return None
    kind = node.get("k")
    if kind == "zero":
        return "0"
    if kind == "param":
        name = str(node.get("n", ""))
        return name if name and name.replace("_", "a").isalnum() else None
    if kind == "succ":
        inner = _universe_level_expr(node.get("of"))
        return f"({inner} + 1)" if inner is not None else None
    if kind in ("max", "imax"):
        left = _universe_level_expr(node.get("a"))
        right = _universe_level_expr(node.get("b"))
        return f"{kind} ({left}) ({right})" if left is not None and right is not None else None
    return None


def _sort_type_syntax(node: dict[str, Any] | None) -> str | None:
    if node is None:
        return "Type"
    level = node.get("level") if isinstance(node, dict) else None
    if not isinstance(level, dict):
        return "Type"
    if level.get("k") == "zero":
        return "Prop"
    if level.get("k") == "succ":
        inner = level.get("of")
        if isinstance(inner, dict) and inner.get("k") == "zero":
            return "Type"
        inner_expr = _universe_level_expr(inner)
        return f"Type {inner_expr}" if inner_expr is not None else None
    expr = _universe_level_expr(level)
    return f"Sort ({expr})" if expr is not None else None


def _render_exact_lean_term(node: Any, ctx: list[str], binders: list[str] | None = None) -> str | None:
    """Reify a complete extracted Expr without dropping implicit evidence."""
    binders = list(binders or [])
    if not isinstance(node, dict):
        return None
    kind = node.get("k")
    if kind == "bvar":
        idx = int(node.get("i", -1))
        if idx < 0:
            return None
        if idx < len(binders):
            return binders[idx]
        idx -= len(binders)
        return ctx[idx] if idx < len(ctx) else None
    if kind == "const":
        name = str(node.get("n", ""))
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", name):
            return None
        levels = node.get("ls", [])
        if not isinstance(levels, list):
            return None
        rendered_levels = [_universe_level_expr(level) for level in levels]
        if any(level is None for level in rendered_levels):
            return None
        suffix = ".{" + ", ".join(level for level in rendered_levels if level is not None) + "}" if levels else ""
        return f"_root_.{name}{suffix}"
    if kind == "nat":
        return str(int(node.get("v", 0)))
    if kind == "sort":
        level = _universe_level_expr(node.get("level"))
        return f"(Sort ({level}))" if level is not None else None
    if kind == "proj":
        struct_name = str(node.get("s", ""))
        index = int(node.get("i", -1))
        inner = _render_exact_lean_term(node.get("e"), ctx, binders)
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", struct_name) or index < 0 or inner is None:
            return None
        return f"(_root_.{struct_name}.proj_{index} {inner})"
    if kind == "app":
        fn_node = node.get("fn")
        args = node.get("args")
        if not isinstance(fn_node, dict) or not isinstance(args, list):
            return None
        fn = _render_exact_lean_term(fn_node, ctx, binders)
        rendered = [_render_exact_lean_term(arg, ctx, binders) for arg in args]
        if fn is None or any(arg is None for arg in rendered):
            return None
        if fn_node.get("k") == "const":
            fn = "@" + fn
        suffix = " " + " ".join(arg for arg in rendered if arg is not None) if rendered else ""
        return f"({fn}{suffix})"
    if kind in ("lam", "forall"):
        name = _clean_binder_name(str(node.get("n", "x")), "x", set(ctx) | set(binders))
        domain = _render_exact_lean_term(node.get("dom"), ctx, binders)
        body = node.get("body")
        if domain is None or not isinstance(body, dict):
            return None
        bi = str(node.get("bi", "default"))
        binder = f"{{{name} : {domain}}}" if bi == "implicit" else (
            f"⦃{name} : {domain}⦄" if bi == "strictImplicit" else (
                f"[{name} : {domain}]" if bi == "instImplicit" else f"({name} : {domain})"
            )
        )
        rendered_body = _render_exact_lean_term(body, ctx, [name, *binders])
        if rendered_body is None:
            return None
        return f"(fun {binder} => {rendered_body})" if kind == "lam" else f"(∀ {binder}, {rendered_body})"
    if kind == "let":
        name = _clean_binder_name(str(node.get("n", "x")), "x", set(ctx) | set(binders))
        ty = _render_exact_lean_term(node.get("ty"), ctx, binders)
        val = _render_exact_lean_term(node.get("val"), ctx, binders)
        body = _render_exact_lean_term(node.get("body"), ctx, [name, *binders])
        if ty is None or val is None or body is None:
            return None
        return f"(let {name} : {ty} := {val}; {body})"
    return None


def _bvar_dependencies(node: Any, ctx: list[str]) -> tuple[str, ...] | None:
    found: list[str] = []
    unresolved = False

    def visit(value: Any, depth: int = 0) -> None:
        nonlocal unresolved
        if isinstance(value, dict):
            if value.get("k") == "bvar":
                idx = int(value.get("i", -1)) - depth
                if idx >= 0:
                    if idx < len(ctx):
                        found.append(ctx[idx])
                    else:
                        unresolved = True
            next_depth = depth + (1 if value.get("k") in ("lam", "forall", "let") else 0)
            for child in value.values():
                visit(child, next_depth)
        elif isinstance(value, list):
            for child in value:
                visit(child, depth)

    visit(node)
    return None if unresolved else tuple(dict.fromkeys(found))


def _is_typeclass_dom(dom: dict[str, Any] | None, bi: str) -> bool:
    if bi == "instImplicit":
        return True
    head = _head_const(dom)
    if head == "Module.Basis" or (head is not None and head.endswith(".Module.Basis")):
        return False
    if head and any(head == p or head.startswith(p + ".") or head.endswith("." + p) for p in _KNOWN_TYPECLASS_PREFIXES):
        return True
    return False


def _decode_typeclass(dom: dict[str, Any], ctx: list[str]) -> TypeclassConstraint:
    head = _head_const(dom) or "Typeclass"
    args_raw = dom.get("args", []) if dom.get("k") == "app" else []
    short_head = head.split(".")[-1]
    if short_head == "Fact" and len(args_raw) == 1:
        rendered = _render_lean_expr_term(args_raw[0], ctx)
        return TypeclassConstraint(head, (rendered or "?",))
    if short_head == "IsLocalRing" and args_raw:
        rendered = _render_lean_expr_term(args_raw[0], ctx)
        return TypeclassConstraint(head, (rendered or "?",))
    if (head == "Module.Finite" or head.endswith(".Module.Finite")) and len(args_raw) >= 2:
        rendered = (_render_lean_expr_term(args_raw[0], ctx), _render_lean_expr_term(args_raw[1], ctx))
        return TypeclassConstraint(head, tuple(arg or "?" for arg in rendered))
    if short_head in ("Field", "CommRing", "Finite", "Fintype", "FiniteDimensional") and args_raw:
        rendered = _render_lean_expr_term(args_raw[0], ctx)
        return TypeclassConstraint(head, (rendered or "?",))
    if short_head == "CharP" and len(args_raw) >= 2:
        rendered = (_render_lean_expr_term(args_raw[0], ctx), _render_lean_expr_term(args_raw[-1], ctx))
        return TypeclassConstraint(head, tuple(arg or "?" for arg in rendered))
    if short_head == "PerfectRing" and len(args_raw) >= 2:
        rendered = (_render_lean_expr_term(args_raw[0], ctx), _render_lean_expr_term(args_raw[1], ctx))
        return TypeclassConstraint(head, tuple(arg or "?" for arg in rendered))
    if short_head == "Algebra" and len(args_raw) >= 2:
        rendered = (_render_lean_expr_term(args_raw[0], ctx), _render_lean_expr_term(args_raw[1], ctx))
        return TypeclassConstraint(head, tuple(arg or "?" for arg in rendered))
    rendered_args: list[str] = []
    for a in args_raw:
        k = a.get("k")
        if k == "bvar":
            idx = int(a.get("i", 0))
            rendered_args.append(ctx[idx] if 0 <= idx < len(ctx) else f"#{idx}")
        elif k == "const":
            cn = str(a.get("n", ""))
            if not cn.startswith("inst"):
                rendered_args.append(cn.split(".")[-1])
        elif k == "app":
            hc = _head_const(a)
            if hc and not hc.startswith("inst"):
                rendered_args.append(hc.split(".")[-1])
    return TypeclassConstraint(class_name=head, args=tuple(rendered_args[:3]))


def _decode_type(node: dict[str, Any] | None, ctx: list[str], type_params: dict[str, str]) -> MathType:
    if not isinstance(node, dict):
        return UnknownType("?")
    k = node.get("k")
    if k == "const":
        n = str(node.get("n", ""))
        if n in _SCALAR_CONST_MAP:
            return _SCALAR_CONST_MAP[n]
        short = n.split(".")[-1]
        if short in _SCALAR_CONST_MAP:
            return _SCALAR_CONST_MAP[short]
        return SpaceType(short, structure_kind="Type")
    if k == "bvar":
        idx = int(node.get("i", 0))
        if 0 <= idx < len(ctx):
            vname = ctx[idx]
            return SpaceType(vname, structure_kind=type_params.get(vname, "Type"))
        return UnknownType(f"bvar{idx}")
    if k == "app":
        head = _head_const(node) or ""
        args = node.get("args", [])
        # Preserve complete map-family binder types, including universe
        # parameters and the exact typeclass dictionaries. Their shortened
        # display names are not sufficient for reconstructed telescopes.
        if head in {
            "LinearMap", "ContinuousLinearMap", "MonoidHom", "RingHom",
            "RingEquiv", "LinearEquiv", "AlgHom", "Equiv",
        }:
            exact = _render_exact_lean_term(node, ctx)
            if exact is not None:
                return LeanTypeExpr(exact, head)
        if head == "Module.Basis":
            exact = _render_exact_lean_term(node, ctx)
            if exact is None:
                return UnknownType("Module.Basis")
            return LeanTypeExpr(exact, head)
        if (
            head == "Finsupp"
            and len(args) == 3
            and all(isinstance(a, dict) and a.get("k") in ("const", "bvar") for a in args[:2])
        ):
            return FinsuppType(
                _decode_type(args[0], ctx, type_params),
                _decode_type(args[1], ctx, type_params),
                zero_instance_term=_render_lean_expr_term(args[2], ctx),
            )
        if head == "Set" and args:
            return SetType(_decode_type(args[0], ctx, type_params))
        if head == "ZMod" and args:
            nv = _extract_nat_lit(args[0])
            if nv is not None:
                return ZModType(str(nv))
        if head == "Matrix" and len(args) >= 3:
            dim_s = _extract_dim_name(args[0], ctx)
            elem_ty = _decode_type(args[2], ctx, type_params)
            if dim_s == "2":
                return Mat2Type(elem_ty)
            return MatrixType(dim_s, elem_ty)
        if head in ("Morph.Mat2", "Mat2") and args:
            return Mat2Type(_decode_type(args[0], ctx, type_params))
        if head in ("Submodule", "Subspace") and len(args) >= 2:
            return SubspaceType(_decode_type(args[1], ctx, type_params))
        if head == "MeasureTheory.Measure" and args:
            return MeasureType(_decode_type(args[0], ctx, type_params))
        if head == "ContinuousLinearMap" and len(args) >= 5:
            return BoundedLinearMapType(
                _decode_type(args[3], ctx, type_params),
                _decode_type(args[4], ctx, type_params),
            )
        if head == "LinearMap" and len(args) >= 7:
            # args = [R, S, instR, instS, sigma, M, N, instAddM, instAddN, instModuleRM, instModuleSN]
            return LinearMapType(
                _decode_type(args[0], ctx, type_params),
                _decode_type(args[5], ctx, type_params),
                _decode_type(args[6], ctx, type_params),
            )
        if head == "MonoidHom" and len(args) >= 2:
            return GroupHomType(
                _decode_type(args[0], ctx, type_params),
                _decode_type(args[1], ctx, type_params),
            )
        if head == "Fin" and args:
            nv = _extract_nat_lit(args[0])
            if nv is not None:
                return SpaceType(f"Fin {nv}", structure_kind="Fin")
        exact = _render_exact_lean_term(node, ctx)
        if exact is not None:
            return LeanTypeExpr(exact, head)
        return SpaceType(head.split(".")[-1] if head else "Type", structure_kind="Type")
    if k == "forall":
        dom_t = _decode_type(node.get("dom"), ctx, type_params)
        cod_t = _decode_type(node.get("body"), ["_"] + ctx, type_params)
        return FnType(dom_t, cod_t)
    return UnknownType("?")


def _extract_nat_lit(node: dict[str, Any] | None) -> int | None:
    if not isinstance(node, dict):
        return None
    k = node.get("k")
    if k == "nat":
        return int(node.get("v", 0))
    if k == "const" and node.get("n") in ("Nat.zero", "Zero.zero"):
        return 0
    if k == "app":
        head = _head_const(node) or ""
        args = node.get("args", [])
        if head == "OfNat.ofNat" and len(args) >= 2:
            return _extract_nat_lit(args[1])
        if head == "Nat.succ" and len(args) == 1:
            inner = _extract_nat_lit(args[0])
            return inner + 1 if inner is not None else None
        if head == "Int.ofNat" and len(args) == 1:
            return _extract_nat_lit(args[0])
    return None


def _extract_dim_name(node: dict[str, Any] | None, ctx: list[str]) -> str:
    if not isinstance(node, dict):
        return "n"
    if node.get("k") == "bvar":
        idx = int(node.get("i", 0))
        return ctx[idx] if 0 <= idx < len(ctx) else "n"
    if node.get("k") == "app" and _head_const(node) == "Fin" and node.get("args"):
        nv = _extract_nat_lit(node["args"][0])
        if nv is not None:
            return str(nv)
        if node["args"][0].get("k") == "bvar":
            idx = int(node["args"][0].get("i", 0))
            return ctx[idx] if 0 <= idx < len(ctx) else "n"
    return "n"


def _is_prop_like(node: dict[str, Any] | None, ctx: list[str], prop_vars: set[str]) -> bool:
    """Determine whether a `Lean.Expr` domain represents a logical proposition rather than a data type."""
    if not isinstance(node, dict):
        return False
    k = node.get("k")
    if k == "const":
        return node.get("n") in ("True", "False")
    if k == "bvar":
        idx = int(node.get("i", 0))
        return 0 <= idx < len(ctx) and ctx[idx] in prop_vars
    if k == "app":
        head = _head_const(node) or ""
        return head in (
            "Eq", "Ne", "LT.lt", "LE.le", "GT.gt", "GE.ge", "Not", "And", "Or", "Iff",
            "Exists", "Membership.mem", "HasSubset.Subset", "Dvd.dvd", "Continuous",
            "Filter.Tendsto", "LinearMap.IsSymmetric", "Matrix.PosSemidef", "Nat.Prime",
            "Int.ModEq", "Nat.ModEq", "Even", "Odd", "Injective", "Function.Injective",
            "Function.Surjective", "Function.Bijective", "Monotone", "Antitone",
        ) or head.endswith(".IsSymmetric") or head.endswith(".PosSemidef")
    if k == "forall":
        # A `forall` whose body is Prop-like is itself a Prop (implication or universal quantifier)
        bn = _clean_binder_name(str(node.get("n", "")), "x", set(ctx) | prop_vars)
        local_props = prop_vars | {bn} if _sort_type_syntax(node.get("dom")) == "Prop" else prop_vars
        return _is_prop_like(node.get("body"), [bn] + ctx, local_props)
    return False


class LeanExprDecoder:
    """Stateful reverse semantic decoder `D_Lean` preserving opaque obligations & semantic hazards."""

    def __init__(self, *, synthetic_binders: bool = False) -> None:
        self.opaque_terms: list[str] = []
        self.structured_syntax_terms: list[str] = []
        self.semantic_hazards: list[str] = []
        self.used_names: set[str] = set()
        self.prop_vars: set[str] = set()
        self.type_params: dict[str, str] = {}
        self.var_types: dict[str, MathType] = {}
        self.inst_binders: dict[str, tuple[str, tuple[Any, ...]]] = {}
        self.synthetic_binders = synthetic_binders

    def _record_opaque(self, name: str) -> None:
        if name not in self.opaque_terms:
            self.opaque_terms.append(name)

    def _record_hazard(self, tag: str) -> None:
        if tag not in self.semantic_hazards:
            self.semantic_hazards.append(tag)

    def _decode_lean_syntax(
        self, node: Any, ctx: list[str], bound: list[str] | None = None
    ) -> LeanExprSyntaxNode | None:
        """Reify supported Lean Expr constructors without reducing them.

        Local references are resolved to stable telescope/binder identities at
        decode time. Every application argument and constant universe level is
        retained. Unsupported Expr constructors return `None` and stay opaque.
        """
        bound = list(bound or [])
        if not isinstance(node, dict):
            return None
        kind = node.get("k")
        if kind == "bvar":
            index = node.get("i")
            if type(index) is not int or index < 0:
                return None
            if index < len(bound):
                return LeanExprSyntaxNode("local", local_id=bound[index])
            index -= len(bound)
            return LeanExprSyntaxNode("local", local_id=ctx[index]) if index < len(ctx) else None
        if kind == "const":
            name = str(node.get("n", ""))
            levels = node.get("ls", [])
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", name) or not isinstance(levels, list):
                return None
            rendered_levels = tuple(_universe_level_expr(level) for level in levels)
            if any(level is None for level in rendered_levels):
                return None
            return LeanExprSyntaxNode("const", name=name, levels=rendered_levels)
        if kind == "nat":
            value = node.get("v")
            return LeanExprSyntaxNode("nat", value=value) if type(value) is int and value >= 0 else None
        if kind == "sort":
            level = _universe_level_expr(node.get("level"))
            return LeanExprSyntaxNode("sort", levels=(level,)) if level is not None else None
        if kind == "app":
            fn = self._decode_lean_syntax(node.get("fn"), ctx, bound)
            args = node.get("args")
            if fn is None or not isinstance(args, list) or not args:
                return None
            decoded_args = [self._decode_lean_syntax(arg, ctx, bound) for arg in args]
            if any(arg is None for arg in decoded_args):
                return None
            return LeanExprSyntaxNode("app", children=(fn, *decoded_args))
        if kind == "proj":
            structure = str(node.get("s", ""))
            index = node.get("i")
            value = self._decode_lean_syntax(node.get("e"), ctx, bound)
            if (not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", structure)
                or type(index) is not int or index < 0 or value is None):
                return None
            return LeanExprSyntaxNode("proj", name=structure, value=index, children=(value,))
        if kind in ("lam", "forall"):
            raw_name = str(node.get("n", "x"))
            name = self._syntax_binder_name(raw_name, ctx, bound)
            domain = self._decode_lean_syntax(node.get("dom"), ctx, bound)
            body = self._decode_lean_syntax(node.get("body"), ctx, [name, *bound])
            binder_info = str(node.get("bi", "default"))
            if domain is None or body is None or binder_info not in ("implicit", "strictImplicit", "instImplicit", "default"):
                return None
            return LeanExprSyntaxNode(kind, name=name, children=(domain, body), binder_info=binder_info)
        if kind == "let":
            name = self._syntax_binder_name(str(node.get("n", "x")), ctx, bound)
            ty = self._decode_lean_syntax(node.get("ty"), ctx, bound)
            value = self._decode_lean_syntax(node.get("val"), ctx, bound)
            body = self._decode_lean_syntax(node.get("body"), ctx, [name, *bound])
            if ty is None or value is None or body is None:
                return None
            return LeanExprSyntaxNode("let", name=name, children=(ty, value, body))
        return None

    def _syntax_binder_name(self, raw: str, ctx: list[str], bound: list[str]) -> str:
        if self.synthetic_binders:
            raw = f"morph_local_{len(bound)}"
        return _clean_binder_name(raw, "x", set(self.used_names) | set(ctx) | set(bound))

    @staticmethod
    def _syntax_local_dependencies(node: LeanExprSyntaxNode) -> tuple[str, ...]:
        found: list[str] = []

        def visit(current: LeanExprSyntaxNode, bound: set[str]) -> None:
            if current.kind == "local":
                if current.local_id not in bound and current.local_id not in found:
                    found.append(current.local_id)
                return
            if current.kind in ("lam", "forall"):
                visit(current.children[0], bound)
                visit(current.children[1], bound | {current.name})
                return
            if current.kind == "let":
                visit(current.children[0], bound)
                visit(current.children[1], bound)
                visit(current.children[2], bound | {current.name})
                return
            for child in current.children:
                visit(child, bound)

        visit(node, set())
        return tuple(found)

    def _opaque_syntax(self, node: Any, ctx: list[str]) -> LeanExprSyntax | None:
        syntax = self._decode_lean_syntax(node, ctx)
        if syntax is None:
            return None
        self._record_hazard("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL")
        head = _head_const(node) if isinstance(node, dict) else None
        label = head or "structured_lean_expr"
        self._record_opaque(label)
        if label not in self.structured_syntax_terms:
            self.structured_syntax_terms.append(label)
        return LeanExprSyntax(syntax, self._syntax_local_dependencies(syntax))

    def _decode_linear_map_rtensor(
        self, node: dict[str, Any], ctx: list[str]
    ) -> LinearMapRTensorExpr | None:
        """Retain the complete elaborated `LinearMap.rTensor` telescope.

        The argument order follows the pinned Mathlib declaration: scalar,
        semiring evidence, factor, source, target, three additive structures,
        three module structures, and the source-to-target linear map.
        """
        if _head_const(node) != "LinearMap.rTensor":
            return None
        args = node.get("args")
        fn = node.get("fn")
        if not isinstance(args, list) or len(args) != 12 or not isinstance(fn, dict):
            return None
        if fn.get("k") != "const" or fn.get("n") != "LinearMap.rTensor":
            return None
        terms = [self._decode_lean_syntax(arg, ctx) for arg in args]
        if any(term is None for term in terms):
            return None
        typed_terms = [term for term in terms if term is not None]
        dependencies: list[str] = []
        for term in typed_terms:
            for identity in self._syntax_local_dependencies(term):
                if identity not in dependencies:
                    dependencies.append(identity)
        levels = tuple(_universe_level_expr(level) for level in fn.get("ls", []))
        if any(level is None for level in levels):
            return None
        self._record_hazard("LINEAR_MAP_RTENSOR_OUTSIDE_CERT_FRAGMENT")
        return LinearMapRTensorExpr(
            *typed_terms,
            universe_levels=levels,
            local_dependencies=tuple(dependencies),
        )

    @staticmethod
    def _class_matches(actual: str, expected: str) -> bool:
        return actual == expected or actual.endswith("." + expected)

    def _instance_ref(self, node: dict[str, Any] | None, class_name: str, ctx: list[str]) -> str | None:
        if not isinstance(node, dict) or node.get("k") != "bvar":
            return None
        idx = int(node.get("i", 0))
        if not (0 <= idx < len(ctx)):
            return None
        name = ctx[idx]
        binder = self.inst_binders.get(name)
        if binder is None or not self._class_matches(binder[0], class_name):
            return None
        return name

    def _matching_instance_for_type(
        self, inst_node: dict[str, Any], class_name: str, type_node: dict[str, Any], ctx: list[str]
    ) -> str | None:
        if inst_node.get("k") != "bvar":
            return None
        idx = int(inst_node.get("i", 0))
        if not (0 <= idx < len(ctx)):
            return None
        iname = ctx[idx]
        binder = self.inst_binders.get(iname)
        if binder is None or not self._class_matches(binder[0], class_name):
            return None
        type_key = _resolved_expr_key(type_node, ctx)
        return iname if type_key is not None and binder[1] == (type_key,) else None

    def decode_expr(self, node: dict[str, Any] | None, ctx: list[str]) -> Expr:
        if not isinstance(node, dict):
            self._record_opaque("null_expr")
            return CallExpr("opaque:null", ())
        k = node.get("k")

        if k == "bvar":
            idx = int(node.get("i", 0))
            if 0 <= idx < len(ctx):
                vn = ctx[idx]
                return Var(vn, ty=self.var_types.get(vn))
            self._record_opaque(f"bvar#{idx}")
            return Var(f"x_{idx}")

        if k == "nat":
            return IntLit(int(node.get("v", 0)))

        if k == "const":
            cn = str(node.get("n", ""))
            if cn in ("Bool.true", "true"):
                return BoolLit(True)
            if cn in ("Bool.false", "false"):
                return BoolLit(False)
            if cn in ("Nat.zero", "Zero.zero"):
                return IntLit(0)
            if cn in ("One.one",):
                return IntLit(1)
            if cn == "Real.pi":
                return Var("pi", ty=REAL)
            exact_syntax = self._opaque_syntax(node, ctx)
            if exact_syntax is not None:
                return exact_syntax
            short = cn.split(".")[-1]
            self._record_opaque(cn)
            return CallExpr(f"opaque:{short}", ())

        if k == "lam":
            raw_n = str(node.get("n", "x"))
            vn = _clean_binder_name(raw_n, "x", self.used_names)
            vty = _decode_type(node.get("dom"), ctx, self.type_params)
            body = self.decode_expr(node.get("body"), [vn] + ctx)
            return LambdaExpr(vn, body, var_type=vty)

        if k == "app":
            head = _head_const(node) or ""
            args = node.get("args", [])

            if head == "LinearMap.rTensor":
                rtensor = self._decode_linear_map_rtensor(node, ctx)
                if rtensor is not None:
                    return rtensor

            if head == "TensorProduct.tmul":
                if len(args) != 10:
                    self._record_opaque("TensorProduct.tmul:unexpected_arity")
                    return CallExpr("opaque:TensorProduct.tmul", ())
                rendered = [_render_exact_lean_term(arg, ctx) for arg in args]
                dependencies = _bvar_dependencies(args, ctx)
                if any(term is None for term in rendered) or dependencies is None:
                    self._record_opaque("TensorProduct.tmul:unreifiable_argument")
                    return CallExpr("opaque:TensorProduct.tmul", ())
                self._record_hazard("TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT")
                return TensorProductTmulExpr(
                    scalar_type=rendered[0],
                    scalar_ring_evidence=rendered[1],
                    left_type=rendered[2],
                    right_type=rendered[3],
                    left_add_monoid_evidence=rendered[4],
                    right_add_monoid_evidence=rendered[5],
                    left_module_evidence=rendered[6],
                    right_module_evidence=rendered[7],
                    left_value=rendered[8],
                    right_value=rendered[9],
                    local_dependencies=dependencies,
                )

            if head == "Ideal.span":
                if len(args) != 3:
                    self._record_opaque("Ideal.span:unexpected_arity")
                    self._record_hazard("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL")
                    return CallExpr("opaque:Ideal.span", ())
                syntax = [self._decode_lean_syntax(arg, ctx) for arg in args]
                if any(item is None for item in syntax):
                    self._record_opaque("Ideal.span:unreifiable_argument")
                    self._record_hazard("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL")
                    return CallExpr("opaque:Ideal.span", ())
                self._record_hazard("IDEAL_SPAN_OUTSIDE_CERT_FRAGMENT")
                dependencies: list[str] = []
                for item in syntax:
                    for identity in self._syntax_local_dependencies(item):
                        if identity not in dependencies:
                            dependencies.append(identity)
                return IdealSpanExpr(
                    syntax[0], syntax[1], syntax[2], local_dependencies=tuple(dependencies)
                )

            # Numeric literals via OfNat.ofNat α n inst
            if head == "OfNat.ofNat" and len(args) >= 2:
                nv = _extract_nat_lit(args[1])
                if nv is not None:
                    return IntLit(nv)

            # Zero / One polymorphic constants
            if head in ("Zero.zero", "Nat.zero"):
                return IntLit(0)
            if head in ("One.one",):
                return IntLit(1)

            # Exact coercions (lossless Nat->Int, Int->Rat, Rat->Real)
            if head in ("Nat.cast", "Int.cast", "Rat.cast", "Int.ofNat") and args:
                return self.decode_expr(args[-1], ctx)

            # Negative literals & unary negation
            if head == "Neg.neg" and args:
                inner = self.decode_expr(args[-1], ctx)
                if isinstance(inner, IntLit):
                    return IntLit(-inner.value)
                return UnaryOp("neg", inner)
            if head == "Int.negOfNat" and args:
                nv = _extract_nat_lit(args[-1])
                if nv is not None:
                    return IntLit(-nv)
                return UnaryOp("neg", self.decode_expr(args[-1], ctx))
            if head == "Int.negSucc" and args:
                nv = _extract_nat_lit(args[-1])
                if nv is not None:
                    return IntLit(-(nv + 1))

            # Binary arithmetic: HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv, HPow.hPow
            if head == "HAdd.hAdd" and len(args) >= 2:
                return BinOp("add", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head in ("Add.add", "Nat.add", "Int.add") and len(args) >= 2:
                return BinOp("add", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))

            if head in ("HSub.hSub", "Sub.sub", "Nat.sub", "Int.sub") and len(args) >= 2:
                # Preserve Nat truncated subtraction distinction!
                if head == "Nat.sub" or (len(args) >= 6 and _head_const(args[0]) == "Nat"):
                    self._record_hazard("NAT_TRUNCATED_SUBTRACTION")
                return BinOp("sub", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))

            if head in ("HMul.hMul", "Mul.mul", "Nat.mul", "Int.mul") and len(args) >= 2:
                return BinOp("mul", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))

            if head in ("HDiv.hDiv", "Div.div", "Nat.div", "Int.div", "Int.tdiv", "Int.ediv") and len(args) >= 2:
                if head in ("Nat.div", "Int.div", "Int.tdiv", "Int.ediv") or (
                    len(args) >= 6 and _head_const(args[0]) in ("Nat", "Int")
                ):
                    self._record_hazard("INT_OR_NAT_TRUNCATED_DIVISION")
                else:
                    self._record_hazard("LEAN_TOTALIZED_FIELD_DIVISION")
                return BinOp("div", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))

            if head in ("HPow.hPow", "Pow.pow", "Nat.pow") and len(args) >= 2:
                return BinOp("pow", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))

            # Common Mathlib mathematical functions & operators
            if head == "Inv.inv" and args:
                self._record_hazard("LEAN_TOTALIZED_FIELD_DIVISION")
                return BinOp("div", IntLit(1), self.decode_expr(args[-1], ctx))
            if head in ("Abs.abs", "abs") and args:
                return CallExpr("abs", (self.decode_expr(args[-1], ctx),))
            if head in ("Norm.norm", "norm") and args:
                return CallExpr("norm", (self.decode_expr(args[-1], ctx),))
            if head in ("Inner.inner", "inner") and len(args) >= 2:
                return CallExpr("inner", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head == "Real.sqrt" and args:
                return CallExpr("sqrt", (self.decode_expr(args[-1], ctx),))
            if head in ("Real.sin", "Real.cos", "Real.exp", "Real.log") and args:
                return CallExpr(head.split(".")[-1], (self.decode_expr(args[-1], ctx),))
            if head == "Matrix.det" and args:
                return CallExpr("det", (self.decode_expr(args[-1], ctx),))
            if head == "Matrix.trace" and args:
                return CallExpr("trace", (self.decode_expr(args[-1], ctx),))
            if head == "Matrix.transpose" and args:
                return CallExpr("transpose", (self.decode_expr(args[-1], ctx),))
            if head == "Matrix.conjTranspose" and args:
                return CallExpr("conjTranspose", (self.decode_expr(args[-1], ctx),))
            if head in ("Morph.Mat2.det", "Mat2.det") and args:
                return CallExpr("det", (self.decode_expr(args[-1], ctx),))
            if head in ("Morph.Mat2.trace", "Mat2.trace") and args:
                return CallExpr("trace", (self.decode_expr(args[-1], ctx),))
            if head in ("Morph.Mat2.transpose", "Mat2.transpose") and args:
                return CallExpr("transpose", (self.decode_expr(args[-1], ctx),))
            if head in ("Morph.Mat2.mk", "Mat2.mk") and len(args) >= 4:
                return CallExpr(
                    "mat2", tuple(self.decode_expr(a, ctx) for a in args[-4:])
                )
            if head == "Nat.succ" and args:
                return BinOp("add", self.decode_expr(args[-1], ctx), IntLit(1))
            if head in ("Max.max", "max") and len(args) >= 2:
                return CallExpr("max", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head in ("Min.min", "min") and len(args) >= 2:
                return CallExpr("min", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head == "HSMul.hSMul" and len(args) >= 2:
                return BinOp("mul", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head == "Finset.sum" and len(args) >= 2:
                # Finset.sum s f
                lam = args[-1]
                dom_s = args[-2]
                if isinstance(lam, dict) and lam.get("k") == "lam":
                    iv = _clean_binder_name(str(lam.get("n", "i")), "i", set(self.used_names))
                    body_e = self.decode_expr(lam.get("body"), [iv] + ctx)
                    upper_e = self.decode_expr(dom_s, ctx) if _head_const(dom_s) != "Finset.range" else self.decode_expr(dom_s["args"][-1], ctx)
                    return FinSumExpr(iv, IntLit(0), upper_e, body_e, exclusive_upper=(_head_const(dom_s) == "Finset.range"))
            if head == "Equiv.toFun" and len(args) == 4:
                function_node = {"k": "app", "fn": node.get("fn"), "args": args[:-1]}
                function_syntax = self._decode_lean_syntax(function_node, ctx)
                argument_syntax = self._decode_lean_syntax(args[-1], ctx)
                if function_syntax is None or argument_syntax is None:
                    self._record_opaque(f"{head}:unreifiable_application")
                    self._record_hazard("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL")
                    return CallExpr("opaque:equiv_application", ())
                self._record_hazard("TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT")
                dependencies = list(self._syntax_local_dependencies(function_syntax))
                for identity in self._syntax_local_dependencies(argument_syntax):
                    if identity not in dependencies:
                        dependencies.append(identity)
                return TypedMapApplicationExpr(
                    "Equiv", function_syntax, argument_syntax,
                    local_dependencies=tuple(dependencies),
                )

            if head == "DFunLike.coe" and len(args) >= 2:
                if len(args) == 6:
                    map_type_head = _head_const(args[0])
                    # These structures share the same DFunLike application
                    # shape.  The node records only application, so extending
                    # this list adds no homomorphism or linearity laws to the
                    # semantic model.
                    map_kind = next((kind for kind in (
                        "LinearMap", "MonoidHom", "RingHom", "RingEquiv",
                        "LinearEquiv", "AlgHom",
                    )
                                     if map_type_head == kind or (map_type_head or "").endswith("." + kind)), None)
                    # Keep DFunLike application syntax generic. Its codomain
                    # parameter may depend on the input, and a whitelist of
                    # named map structures would silently miss that valid
                    # dependent family. This still carries a semantic hazard:
                    # no algebraic map laws are inferred from this node.
                    map_kind = map_kind or "DFunLike"
                    function_node = {"k": "app", "fn": node.get("fn"), "args": args[:-1]}
                    function_syntax = self._decode_lean_syntax(function_node, ctx)
                    argument_syntax = self._decode_lean_syntax(args[-1], ctx)
                    if function_syntax is None or argument_syntax is None:
                        self._record_opaque(f"DFunLike.coe:{map_kind}:unreifiable_application")
                        self._record_hazard("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL")
                        return CallExpr("opaque:typed_map_application", ())
                    self._record_hazard("TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT")
                    dependencies = list(self._syntax_local_dependencies(function_syntax))
                    for identity in self._syntax_local_dependencies(argument_syntax):
                        if identity not in dependencies:
                            dependencies.append(identity)
                    return TypedMapApplicationExpr(
                        map_kind,
                        function_syntax,
                        argument_syntax,
                        local_dependencies=tuple(dependencies),
                    )
                # Linear/group map application `f x`
                fn_e = self.decode_expr(args[-2], ctx)
                arg_e = self.decode_expr(args[-1], ctx)
                if isinstance(fn_e, LinearMapRTensorExpr):
                    argument = self._decode_lean_syntax(args[-1], ctx)
                    if argument is None:
                        self._record_opaque("LinearMap.rTensor:unreifiable_application_argument")
                        return CallExpr("opaque:LinearMap.rTensor", ())
                    dependencies = list(fn_e.local_dependencies)
                    for identity in self._syntax_local_dependencies(argument):
                        if identity not in dependencies:
                            dependencies.append(identity)
                    return replace(
                        fn_e,
                        application_argument=argument,
                        local_dependencies=tuple(dependencies),
                    )
                fn_name = fn_e.name if isinstance(fn_e, Var) else format_expr(fn_e)
                return CallExpr(fn_name, (arg_e,))

            # Function variable application `f x` where `fn` is a bvar
            fn_node = node.get("fn")
            if isinstance(fn_node, dict) and fn_node.get("k") == "bvar":
                f_idx = int(fn_node.get("i", 0))
                fname = ctx[f_idx] if 0 <= f_idx < len(ctx) else f"f_{f_idx}"
                return CallExpr(fname, tuple(self.decode_expr(a, ctx) for a in args))

            if head == "Nat.card" and len(args) == 1:
                arg_ty = _decode_type(args[0], ctx, self.type_params)
                fin_literal = (
                    isinstance(args[0], dict)
                    and _head_const(args[0]) == "Fin"
                    and bool(args[0].get("args"))
                    and _extract_nat_lit(args[0]["args"][0]) is not None
                )
                if isinstance(arg_ty, ZModType) or (
                    isinstance(arg_ty, SpaceType)
                    and arg_ty.structure_kind == "Fin"
                    and fin_literal
                ) or isinstance(arg_ty, FinsuppType):
                    self._record_hazard("NAT_CARD_OUTSIDE_CERT_FRAGMENT")
                    return NatCardExpr(arg_type=arg_ty)
                if isinstance(args[0], dict) and args[0].get("k") == "bvar":
                    type_idx = int(args[0].get("i", 0))
                    if 0 <= type_idx < len(ctx) and ctx[type_idx] in self.type_params:
                        self._record_hazard("NAT_CARD_OUTSIDE_CERT_FRAGMENT")
                        return NatCardExpr(arg_type=SpaceType(ctx[type_idx], "Type"))


            if head == "Fintype.card" and len(args) == 2:
                instance_binder = self._matching_instance_for_type(args[1], "Fintype", args[0], ctx)
                if instance_binder is not None:
                    self._record_hazard("FINTYPE_CARD_OUTSIDE_CERT_FRAGMENT")
                    return FintypeCardExpr(
                        arg_type=_decode_type(args[0], ctx, self.type_params),
                        instance_binder=instance_binder,
                    )

            # Keep narrow cardinality/tensor fallbacks opaque when their typed
            # evidence checks fail. Other named applications can be retained
            # as structured syntax, but remain outside semantic certification.
            if head not in {
                "Nat.card", "Fintype.card", "Module.finrank",
                "TensorProduct.tmul", "LinearMap.rTensor",
            }:
                exact_syntax = self._opaque_syntax(node, ctx)
                if exact_syntax is not None:
                    return exact_syntax

            # Otherwise record explicitly as opaque (NEVER silently approximate!)
            tag = head or "app"
            self._record_opaque(tag)
            return CallExpr(f"opaque:{tag.split('.')[-1]}", ())

        exact_syntax = self._opaque_syntax(node, ctx)
        if exact_syntax is not None:
            return exact_syntax
        self._record_opaque(str(k))
        return CallExpr(f"opaque:{k}", ())

    def decode_prop(self, node: dict[str, Any] | None, ctx: list[str]) -> PropExpr:
        if not isinstance(node, dict):
            self._record_opaque("null_prop")
            return PredicateProp("opaque:null", ())
        k = node.get("k")

        if k == "const":
            cn = str(node.get("n", ""))
            if cn == "True":
                return PropLit(True)
            if cn == "False":
                return PropLit(False)
            return self._structured_prop(node, ctx)

        if k == "bvar":
            idx = int(node.get("i", 0))
            if 0 <= idx < len(ctx):
                return PropVar(ctx[idx])
            self._record_opaque(f"prop_bvar#{idx}")
            return PropVar(f"P_{idx}")

        if k == "forall":
            dom = node.get("dom")
            body = node.get("body")
            bi = str(node.get("bi", "default"))
            raw_n = str(node.get("n", "x"))
            proof_domain = _is_prop_like(dom, ctx, self.prop_vars)
            if proof_domain and bi == "default" and not _mentions_bound(body):
                lhs = self.decode_prop(dom, ctx)
                name = _clean_binder_name(raw_n, "h", self.used_names)
                rhs = self.decode_prop(body, [name, *ctx])
                return LogicOp("implies", lhs, rhs)
            if bi != "default" or proof_domain:
                return self._structured_prop(node, ctx)
            return self._decode_quantifier("forall", raw_n, dom, body, ctx)

        if k == "app":
            head = _head_const(node) or ""
            args = node.get("args", [])

            if head == "Eq" and len(args) >= 3:
                return Compare("eq", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head == "Ne" and len(args) >= 3:
                return Compare("ne", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head == "LT.lt" and len(args) >= 2:
                return Compare("lt", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head == "LE.le" and len(args) >= 2:
                return Compare("le", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head == "GT.gt" and len(args) >= 2:
                return Compare("gt", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))
            if head == "GE.ge" and len(args) >= 2:
                return Compare("ge", self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx))

            if head == "Not" and len(args) >= 1:
                inner = self.decode_prop(args[-1], ctx)
                # Canonicalize `¬ (a = b)` to `a != b`
                if isinstance(inner, Compare) and inner.op == "eq":
                    return Compare("ne", inner.left, inner.right)
                return NotProp(inner)
            if head == "And" and len(args) >= 2:
                return LogicOp("and", self.decode_prop(args[-2], ctx), self.decode_prop(args[-1], ctx))
            if head == "Or" and len(args) >= 2:
                return LogicOp("or", self.decode_prop(args[-2], ctx), self.decode_prop(args[-1], ctx))
            if head == "Iff" and len(args) >= 2:
                return LogicOp("iff", self.decode_prop(args[-2], ctx), self.decode_prop(args[-1], ctx))

            if head == "Exists" and len(args) >= 2:
                lam = args[-1]
                if isinstance(lam, dict) and lam.get("k") == "lam":
                    return self._decode_quantifier("exists", str(lam.get("n", "y")), args[0], lam.get("body"), ctx)

            if head == "Membership.mem" and len(args) >= 2:
                return InSet(self.decode_expr(args[-1], ctx), self.decode_expr(args[-2], ctx))
            if head == "HasSubset.Subset" and len(args) >= 2:
                return PredicateProp("subset", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head == "Dvd.dvd" and len(args) >= 2:
                return PredicateProp("dvd", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head == "Continuous" and args:
                return PredicateProp("continuous", (self.decode_expr(args[-1], ctx),))
            if head == "Filter.Tendsto":
                return self._structured_prop(node, ctx)
            if head == "LinearMap.IsSymmetric" and args:
                return PredicateProp("is_symmetric", (self.decode_expr(args[-1], ctx),))
            if head == "Matrix.PosSemidef" and args:
                return PredicateProp("pos_semidef", (self.decode_expr(args[-1], ctx),))
            if head == "Nat.Prime" and args:
                return PredicateProp("prime", (self.decode_expr(args[-1], ctx),))
            if head in ("Even", "Odd") and args:
                return PredicateProp(head.lower(), (self.decode_expr(args[-1], ctx),))
            if head in ("Int.ModEq", "Nat.ModEq") and len(args) >= 3:
                return PredicateProp(
                    "congr_mod",
                    (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx), self.decode_expr(args[-3], ctx)),
                )
            if head == "Function.Injective" and args:
                return PredicateProp("injective", (self.decode_expr(args[-1], ctx),))
            if head == "Function.Surjective" and args:
                return PredicateProp("surjective", (self.decode_expr(args[-1], ctx),))
            if head == "Monotone" and args:
                return PredicateProp("monotone", (self.decode_expr(args[-1], ctx),))

            # Predicate variable application `P x`
            fn_node = node.get("fn")
            if isinstance(fn_node, dict) and fn_node.get("k") == "bvar":
                f_idx = int(fn_node.get("i", 0))
                fname = ctx[f_idx] if 0 <= f_idx < len(ctx) else f"P_{f_idx}"
                return PredicateProp(fname, tuple(self.decode_expr(a, ctx) for a in args))

        return self._structured_prop(node, ctx)

    def _decode_quantifier(self, quantifier: str, raw: str, domain: Any, body: Any, ctx: list[str]) -> PropExpr:
        name = _clean_binder_name(raw, "x", self.used_names)
        ty = PROP if _sort_type_syntax(domain) == "Prop" else _decode_type(domain, ctx, self.type_params)
        self.var_types[name] = ty
        if ty == PROP:
            self.prop_vars.add(name)
        try:
            return Quantifier(quantifier, name, ty, self.decode_prop(body, [name, *ctx]))
        finally:
            self.var_types.pop(name)
            self.prop_vars.discard(name)

    def _structured_prop(self, node: dict[str, Any], ctx: list[str]) -> PropExpr:
        syntax = self._opaque_syntax(node, ctx)
        if syntax is not None:
            return LeanPropSyntax(syntax.node, syntax.local_dependencies)
        label = _head_const(node) or str(node.get("k"))
        self._record_opaque(f"prop:{label}")
        return PredicateProp(f"opaque:{label}", ())


def _mentions_bound(node: Any, depth: int = 0) -> bool:
    if not isinstance(node, dict):
        return False
    kind = node.get("k")
    if kind == "bvar":
        return node.get("i") == depth
    if kind in ("lam", "forall", "let"):
        return (_mentions_bound(node.get("body"), depth + 1)
                or any(_mentions_bound(node.get(key), depth) for key in ("dom", "ty", "val")))
    if kind == "app":
        return _mentions_bound(node.get("fn"), depth) or any(
            _mentions_bound(arg, depth) for arg in node.get("args", [])
        )
    return kind == "proj" and _mentions_bound(node.get("e"), depth)


def decode_structured_lean_statement(extracted: ExtractedDeclaration) -> LeanPropSyntax:
    """Transport a closed elaborated type. Lean must check its sort and defeq."""
    if not extracted.ok:
        raise ValueError(extracted.error or "Lean statement extraction failed")
    decoder = LeanExprDecoder(synthetic_binders=True)
    syntax = decoder._decode_lean_syntax(extracted.type_expr, [])
    if syntax is None:
        raise ValueError("unsupported or out-of-scope node in elaborated Lean statement")
    syntax = LeanExprSyntaxNode.from_dict(syntax.to_dict())
    return LeanPropSyntax(syntax)


def _is_cert_fragment_type(ty: MathType) -> bool:
    return ty in (NAT, INT, RAT, REAL, PROP)


def decode_lean_declaration(extracted: ExtractedDeclaration) -> DecodedStatement:
    """Decode an extracted Lean declaration's elaborated `type_expr` into MORPH's shared `TheoremAST`."""
    if not extracted.ok or extracted.type_expr is None:
        return DecodedStatement(
            theorem_name=extracted.name,
            opaque_terms=[extracted.error or "extraction_failed"],
        )

    decoder = LeanExprDecoder()
    if extracted.is_classical:
        decoder._record_hazard("CLASSICAL_CHOICE_AXIOM")

    binders: list[Binder] = []
    type_params: list[tuple[str, str]] = []
    tc_constraints: list[TypeclassConstraint] = []
    assumptions: list[Assumption] = []
    telescope_arguments: list[str] = []
    telescope_binder_info: dict[str, str] = {}

    ctx: list[str] = []
    cur = extracted.type_expr
    hyp_idx = 0

    # Unwrap outer telescope of `forallE` binders into type params, typeclasses, binders, and hypotheses
    while isinstance(cur, dict) and cur.get("k") == "forall":
        raw_n = str(cur.get("n", "x"))
        bi = str(cur.get("bi", "default"))
        dom = cur.get("dom")
        body = cur.get("body")

        # Sort 0 is Prop: its inhabitants are proposition variables, not
        # universe/type parameters. Register them before decoding hypotheses.
        if _is_sort_type(dom) and _sort_type_syntax(dom) == "Prop":
            vn = _clean_binder_name(raw_n, "p", decoder.used_names)
            decoder.var_types[vn] = PROP
            decoder.prop_vars.add(vn)
            binders.append(Binder(vn, PROP, binder_info=bi))
            telescope_arguments.append(vn)
            telescope_binder_info[vn] = bi
            ctx.insert(0, vn)
            cur = body
            continue

        if _is_sort_type(dom):
            tp = _clean_binder_name(raw_n, "α", decoder.used_names)
            sort_syntax = _sort_type_syntax(dom)
            if sort_syntax is None:
                decoder._record_hazard("UNSUPPORTED_UNIVERSE_LEVEL")
                decoder._record_opaque("universe_level")
                sort_syntax = "Type"
            type_params.append((tp, sort_syntax))
            telescope_arguments.append(tp)
            telescope_binder_info[tp] = bi
            decoder.type_params[tp] = "Type"
            ctx.insert(0, tp)
            cur = body
            continue

        if _is_typeclass_dom(dom, bi):
            tc = _decode_typeclass(dom, ctx)
            iname = _clean_binder_name(f"_inst_{len(tc_constraints) + 1}", "_inst", decoder.used_names)
            exact_class_type = _render_exact_lean_term(dom, ctx)
            if exact_class_type is None:
                decoder._record_opaque("instance_type_expression")
            local_dependencies = _bvar_dependencies(dom, ctx)
            if local_dependencies is None:
                decoder._record_opaque("instance_type_local_dependency")
                local_dependencies = ()
            tc_constraints.append(
                TypeclassConstraint(
                    tc.class_name,
                    tc.args,
                    binder_name=iname,
                    exact_type=exact_class_type,
                    local_dependencies=local_dependencies,
                )
            )
            telescope_arguments.append(iname)
            telescope_binder_info[iname] = bi
            dom_args = dom.get("args", []) if isinstance(dom, dict) and dom.get("k") == "app" else []
            inst_arg_keys = tuple(_resolved_expr_key(arg, ctx) for arg in dom_args)
            decoder.inst_binders[iname] = (tc.class_name, inst_arg_keys)
            ctx.insert(0, iname)
            cur = body
            continue

        if _is_prop_like(dom, ctx, decoder.prop_vars):
            hyp_idx += 1
            hname = _clean_binder_name(raw_n, f"h{hyp_idx}", decoder.used_names)
            prop = decoder.decode_prop(dom, ctx)
            assumptions.append(Assumption(hname, prop, binder_info=bi))
            telescope_arguments.append(hname)
            telescope_binder_info[hname] = bi
            ctx.insert(0, hname)
            cur = body
            continue

        # Data or Prop variable binder
        vn = _clean_binder_name(raw_n, "x", decoder.used_names)
        vty = _decode_type(dom, ctx, decoder.type_params)
        decoder.var_types[vn] = vty
        if vty == PROP:
            decoder.prop_vars.add(vn)
        binders.append(Binder(vn, vty, binder_info=bi))
        telescope_arguments.append(vn)
        telescope_binder_info[vn] = bi
        ctx.insert(0, vn)
        cur = body

    conclusion = decoder.decode_prop(cur, ctx)

    # Check if statement lies inside the certified scalar/FOL fragment (`MorphReverseSemantics.lean`)
    cert_ok = (
        len(decoder.opaque_terms) == 0
        and len(type_params) == 0
        and all(_is_cert_fragment_type(b.ty) for b in binders)
        and "NAT_TRUNCATED_SUBTRACTION" not in decoder.semantic_hazards
        and "NAT_CARD_OUTSIDE_CERT_FRAGMENT" not in decoder.semantic_hazards
        and "FINTYPE_CARD_OUTSIDE_CERT_FRAGMENT" not in decoder.semantic_hazards
        and "LINEAR_MAP_RTENSOR_OUTSIDE_CERT_FRAGMENT" not in decoder.semantic_hazards
        and "TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT" not in decoder.semantic_hazards
        and "IDEAL_SPAN_OUTSIDE_CERT_FRAGMENT" not in decoder.semantic_hazards
        and "UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL" not in decoder.semantic_hazards
    )

    thm_ast = TheoremAST(
        name=extracted.name.replace(".", "_"),
        binders=tuple(binders),
        assumptions=tuple(assumptions),
        conclusion=conclusion,
        steps=(),
        frontend="lean-reverse",
    )

    return DecodedStatement(
        theorem_name=extracted.name,
        binders=binders,
        telescope_arguments=telescope_arguments,
        telescope_binder_info=telescope_binder_info,
        type_params=type_params,
        typeclass_constraints=tc_constraints,
        assumptions=assumptions,
        conclusion=conclusion,
        opaque_terms=decoder.opaque_terms,
        structured_syntax_terms=decoder.structured_syntax_terms,
        semantic_hazards=decoder.semantic_hazards,
        cert_fragment_supported=cert_ok,
        theorem_ast=thm_ast,
    )
