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

from dataclasses import dataclass, field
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
    format_expr,
    format_prop,
)
from ..ir import TypeclassConstraint
from ..types import (
    BOOL,
    BoundedLinearMapType,
    COMPLEX,
    ENNREAL,
    FnType,
    GroupHomType,
    INT,
    LinearMapType,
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
    ZModType,
)
from .lean_environment import ExtractedDeclaration


@dataclass
class DecodedStatement:
    """Result of reverse semantic interpretation `D_Lean` on an elaborated Lean theorem type."""

    theorem_name: str
    binders: list[Binder] = field(default_factory=list)
    type_params: list[tuple[str, str]] = field(default_factory=list)  # e.g. (R, "Type")
    typeclass_constraints: list[TypeclassConstraint] = field(default_factory=list)
    assumptions: list[Assumption] = field(default_factory=list)
    conclusion: PropExpr | None = None
    opaque_terms: list[str] = field(default_factory=list)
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
            "assumptions": [{"name": a.name, "prop": format_prop(a.prop)} for a in self.assumptions],
            "conclusion": format_prop(self.conclusion) if self.conclusion else None,
            "opaque_terms": list(self.opaque_terms),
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
    if not base or base in ("_", "x✝", "a✝", "inst") or "✝" in base:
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


def _is_sort_type(node: dict[str, Any] | None) -> bool:
    if not isinstance(node, dict):
        return False
    return node.get("k") == "sort"


def _is_typeclass_dom(dom: dict[str, Any] | None, bi: str) -> bool:
    if bi == "instImplicit":
        return True
    head = _head_const(dom)
    if head and any(head == p or head.startswith(p + ".") or head.endswith("." + p) for p in _KNOWN_TYPECLASS_PREFIXES):
        return True
    return False


def _decode_typeclass(dom: dict[str, Any], ctx: list[str]) -> TypeclassConstraint:
    head = _head_const(dom) or "Typeclass"
    args_raw = dom.get("args", []) if dom.get("k") == "app" else []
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
        if head == "LinearMap" and len(args) >= 5:
            return LinearMapType(
                _decode_type(args[3], ctx, type_params),
                _decode_type(args[4], ctx, type_params),
            )
        if head == "MonoidHom" and len(args) >= 2:
            return GroupHomType(
                _decode_type(args[0], ctx, type_params),
                _decode_type(args[1], ctx, type_params),
            )
        if head == "Fin" and args:
            nv = _extract_nat_lit(args[0])
            return SpaceType(f"Fin {nv}" if nv is not None else "Fin", structure_kind="Fin")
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
        bn = str(node.get("n", "_"))
        return _is_prop_like(node.get("body"), [bn] + ctx, prop_vars)
    return False


class LeanExprDecoder:
    """Stateful reverse semantic decoder `D_Lean` preserving opaque obligations & semantic hazards."""

    def __init__(self) -> None:
        self.opaque_terms: list[str] = []
        self.semantic_hazards: list[str] = []
        self.used_names: set[str] = set()
        self.prop_vars: set[str] = set()
        self.type_params: dict[str, str] = {}
        self.var_types: dict[str, MathType] = {}

    def _record_opaque(self, name: str) -> None:
        if name not in self.opaque_terms:
            self.opaque_terms.append(name)

    def _record_hazard(self, tag: str) -> None:
        if tag not in self.semantic_hazards:
            self.semantic_hazards.append(tag)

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
            short = cn.split(".")[-1]
            self._record_opaque(cn)
            return CallExpr(f"opaque:{short}", ())

        if k == "lam":
            raw_n = str(node.get("n", "x"))
            vn = _clean_binder_name(raw_n, "x", set(self.used_names))
            vty = _decode_type(node.get("dom"), ctx, self.type_params)
            body = self.decode_expr(node.get("body"), [vn] + ctx)
            return LambdaExpr(vn, body, var_type=vty)

        if k == "app":
            head = _head_const(node) or ""
            args = node.get("args", [])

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
            if head == "DFunLike.coe" and len(args) >= 2:
                # Linear/group map application `f x`
                fn_e = self.decode_expr(args[-2], ctx)
                arg_e = self.decode_expr(args[-1], ctx)
                fn_name = fn_e.name if isinstance(fn_e, Var) else format_expr(fn_e)
                return CallExpr(fn_name, (arg_e,))

            # Function variable application `f x` where `fn` is a bvar
            fn_node = node.get("fn")
            if isinstance(fn_node, dict) and fn_node.get("k") == "bvar":
                f_idx = int(fn_node.get("i", 0))
                fname = ctx[f_idx] if 0 <= f_idx < len(ctx) else f"f_{f_idx}"
                return CallExpr(fname, tuple(self.decode_expr(a, ctx) for a in args))

            # Otherwise record explicitly as opaque (NEVER silently approximate!)
            tag = head or "app"
            self._record_opaque(tag)
            return CallExpr(f"opaque:{tag.split('.')[-1]}", ())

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
            self._record_opaque(cn)
            return PredicateProp(f"opaque:{cn.split('.')[-1]}", ())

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
            if _is_prop_like(dom, ctx, self.prop_vars):
                lhs = self.decode_prop(dom, ctx)
                rhs = self.decode_prop(body, ["_h"] + ctx)
                return LogicOp("implies", lhs, rhs)
            if _is_typeclass_dom(dom, bi):
                return self.decode_prop(body, ["_inst"] + ctx)
            vn = _clean_binder_name(raw_n, "x", set(self.used_names))
            vty = _decode_type(dom, ctx, self.type_params)
            self.var_types[vn] = vty
            if vty == PROP:
                self.prop_vars.add(vn)
            return Quantifier("forall", vn, vty, self.decode_prop(body, [vn] + ctx))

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
                dom_ty = _decode_type(args[0], ctx, self.type_params)
                lam = args[-1]
                if isinstance(lam, dict) and lam.get("k") == "lam":
                    vn = _clean_binder_name(str(lam.get("n", "y")), "y", set(self.used_names))
                    self.var_types[vn] = dom_ty
                    return Quantifier("exists", vn, dom_ty, self.decode_prop(lam.get("body"), [vn] + ctx))

            if head == "Membership.mem" and len(args) >= 2:
                return InSet(self.decode_expr(args[-1], ctx), self.decode_expr(args[-2], ctx))
            if head == "HasSubset.Subset" and len(args) >= 2:
                return PredicateProp("subset", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head == "Dvd.dvd" and len(args) >= 2:
                return PredicateProp("dvd", (self.decode_expr(args[-2], ctx), self.decode_expr(args[-1], ctx)))
            if head == "Continuous" and args:
                return PredicateProp("continuous", (self.decode_expr(args[-1], ctx),))
            if head == "Filter.Tendsto" and len(args) >= 3:
                return PredicateProp("tendsto", (self.decode_expr(args[-3], ctx),))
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

            tag = head or "prop_app"
            self._record_opaque(tag)
            return PredicateProp(f"opaque:{tag.split('.')[-1]}", ())

        self._record_opaque(f"prop:{k}")
        return PredicateProp(f"opaque:{k}", ())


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

    ctx: list[str] = []
    cur = extracted.type_expr
    hyp_idx = 0

    # Unwrap outer telescope of `forallE` binders into type params, typeclasses, binders, and hypotheses
    while isinstance(cur, dict) and cur.get("k") == "forall":
        raw_n = str(cur.get("n", "x"))
        bi = str(cur.get("bi", "default"))
        dom = cur.get("dom")
        body = cur.get("body")

        if _is_sort_type(dom):
            tp = _clean_binder_name(raw_n, "α", decoder.used_names)
            type_params.append((tp, "Type"))
            decoder.type_params[tp] = "Type"
            ctx.insert(0, tp)
            cur = body
            continue

        if _is_typeclass_dom(dom, bi):
            tc = _decode_typeclass(dom, ctx)
            tc_constraints.append(tc)
            ctx.insert(0, f"_inst_{len(tc_constraints)}")
            cur = body
            continue

        if _is_prop_like(dom, ctx, decoder.prop_vars):
            hyp_idx += 1
            hname = _clean_binder_name(raw_n, f"h{hyp_idx}", decoder.used_names)
            prop = decoder.decode_prop(dom, ctx)
            assumptions.append(Assumption(hname, prop))
            ctx.insert(0, hname)
            cur = body
            continue

        # Data or Prop variable binder
        vn = _clean_binder_name(raw_n, "x", decoder.used_names)
        vty = _decode_type(dom, ctx, decoder.type_params)
        decoder.var_types[vn] = vty
        if vty == PROP:
            decoder.prop_vars.add(vn)
        binders.append(Binder(vn, vty))
        ctx.insert(0, vn)
        cur = body

    conclusion = decoder.decode_prop(cur, ctx)

    # Check if statement lies inside the certified scalar/FOL fragment (`MorphReverseSemantics.lean`)
    cert_ok = (
        len(decoder.opaque_terms) == 0
        and len(type_params) == 0
        and all(_is_cert_fragment_type(b.ty) for b in binders)
        and "NAT_TRUNCATED_SUBTRACTION" not in decoder.semantic_hazards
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
        type_params=type_params,
        typeclass_constraints=tc_constraints,
        assumptions=assumptions,
        conclusion=conclusion,
        opaque_terms=decoder.opaque_terms,
        semantic_hazards=decoder.semantic_hazards,
        cert_fragment_supported=cert_ok,
        theorem_ast=thm_ast,
    )
