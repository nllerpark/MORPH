"""Reverse Mathematical Linguistics: Semantic Realization `Generate(m, s)`.

Reuses Round 4's shared AST (`Expr`, `PropExpr`, `Binder`, `Assumption`, `TheoremAST`)
and Montague compositional semantics to realize mathematical objects into:
1. Canonical MORPH Controlled Mathematical Discourse (re-parsable by MORPH's forward
   `parse_rich_discourse` for independent semantic & round-trip certification).
2. Human-readable mathematical English prose (`style="prose"`).
3. Standard mathematical LaTeX (`expr_to_tex`, `prop_to_tex`, `type_to_tex`).

Backed by `Morph.SemGen.semantic_generation_soundness` and `discourse_non_uniqueness`
in `src/lean/MorphSemanticGeneration.lean`.
"""

from __future__ import annotations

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
    UnaryOp,
    Var,
    format_expr,
    format_prop,
)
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
    ZModType,
)


# ---------------------------------------------------------------------------
# 1. Standard Mathematical TeX Realization
# ---------------------------------------------------------------------------


def type_to_tex(ty: MathType) -> str:
    if ty == NAT:
        return r"\mathbb{N}"
    if ty == INT:
        return r"\mathbb{Z}"
    if ty == RAT:
        return r"\mathbb{Q}"
    if ty == REAL:
        return r"\mathbb{R}"
    if ty == COMPLEX:
        return r"\mathbb{C}"
    if ty == ENNREAL:
        return r"[0, \infty]"
    if ty == BOOL:
        return r"\mathbb{B}"
    if ty == PROP:
        return r"\mathrm{Prop}"
    if isinstance(ty, ZModType):
        return rf"\mathbb{{Z}}/{ty.modulus}\mathbb{{Z}}"
    if isinstance(ty, SetType):
        return rf"\mathcal{{P}}({type_to_tex(ty.elem)})"
    if isinstance(ty, Mat2Type):
        return rf"\mathrm{{Mat}}_{{2\times 2}}({type_to_tex(ty.elem)})"
    if isinstance(ty, MatrixType):
        return rf"\mathrm{{Mat}}_{{{ty.dim}\times {ty.dim}}}({type_to_tex(ty.elem)})"
    if isinstance(ty, FnType):
        return rf"({type_to_tex(ty.domain)} \to {type_to_tex(ty.codomain)})"
    if isinstance(ty, LinearMapType):
        return rf"\mathcal{{L}}({type_to_tex(ty.domain)}, {type_to_tex(ty.codomain)})"
    if isinstance(ty, BoundedLinearMapType):
        return rf"\mathcal{{B}}({type_to_tex(ty.domain)}, {type_to_tex(ty.codomain)})"
    if isinstance(ty, GroupHomType):
        return rf"\mathrm{{Hom}}({type_to_tex(ty.domain)}, {type_to_tex(ty.codomain)})"
    if isinstance(ty, SubspaceType):
        return rf"\mathrm{{Subspace}}({type_to_tex(ty.space)})"
    if isinstance(ty, MeasureType):
        return rf"\mathrm{{Measure}}({type_to_tex(ty.space)})"
    if isinstance(ty, SpaceType):
        return ty.name
    return rf"\mathrm{{{ty.render_ir()}}}"


def expr_to_tex(expr: Expr, parent_prec: int = 0) -> str:
    if isinstance(expr, IntLit):
        return str(expr.value)
    if isinstance(expr, RatLit):
        return rf"\frac{{{expr.num}}}{{{expr.den}}}"
    if isinstance(expr, BoolLit):
        return r"\mathrm{true}" if expr.value else r"\mathrm{false}"
    if isinstance(expr, Var):
        if expr.name == "pi":
            return r"\pi"
        return expr.name.replace("_", r"\_") if len(expr.name) > 2 else expr.name
    if isinstance(expr, UnaryOp):
        inner = expr_to_tex(expr.operand, 30)
        return f"-{inner}"
    if isinstance(expr, BinOp):
        if expr.op == "div":
            return rf"\frac{{{expr_to_tex(expr.left, 0)}}}{{{expr_to_tex(expr.right, 0)}}}"
        if expr.op == "pow":
            base = expr_to_tex(expr.left, 40)
            if isinstance(expr.left, (BinOp, UnaryOp)):
                base = f"({base})"
            exp = expr_to_tex(expr.right, 0)
            return f"{base}^{{{exp}}}"
        prec_map = {"add": 10, "sub": 10, "mul": 20}
        op_map = {"add": " + ", "sub": " - ", "mul": r" \cdot "}
        p = prec_map.get(expr.op, 10)
        lhs = expr_to_tex(expr.left, p)
        rhs = expr_to_tex(expr.right, p + (1 if expr.op == "sub" else 0))
        res = f"{lhs}{op_map.get(expr.op, ' ? ')}{rhs}"
        return f"({res})" if p < parent_prec else res
    if isinstance(expr, CallExpr):
        fn = expr.func
        args_t = [expr_to_tex(a, 0) for a in expr.args]
        if fn == "abs" and len(args_t) == 1:
            return rf"\lvert {args_t[0]} \rvert"
        if fn == "norm" and len(args_t) == 1:
            return rf"\lVert {args_t[0]} \rVert"
        if fn == "inner" and len(args_t) == 2:
            return rf"\langle {args_t[0]}, {args_t[1]} \rangle"
        if fn == "sqrt" and len(args_t) == 1:
            return rf"\sqrt{{{args_t[0]}}}"
        if fn == "det" and len(args_t) == 1:
            return rf"\det({args_t[0]})"
        if fn in ("tr", "trace") and len(args_t) == 1:
            return rf"\mathrm{{tr}}({args_t[0]})"
        if fn == "transpose" and len(args_t) == 1:
            return rf"{args_t[0]}^{{\top}}"
        if fn == "conjTranspose" and len(args_t) == 1:
            return rf"{args_t[0]}^{{*}}"
        if fn in ("sin", "cos", "exp", "log") and len(args_t) == 1:
            return rf"\{fn}({args_t[0]})"
        if fn.startswith("opaque:"):
            raw = fn.split(":", 1)[1].replace("_", r"\_")
            return rf"\mathrm{{{raw}}}"
        safe_fn = fn.replace("_", r"\_")
        return rf"\mathrm{{{safe_fn}}}({', '.join(args_t)})"
    if isinstance(expr, LambdaExpr):
        return rf"({expr.var} \mapsto {expr_to_tex(expr.body, 0)})"
    if isinstance(expr, FinSumExpr):
        hi = f"{expr_to_tex(expr.upper)} - 1" if expr.exclusive_upper else expr_to_tex(expr.upper)
        return rf"\sum_{{{expr.var}={expr_to_tex(expr.lower)}}}^{{{hi}}} {expr_to_tex(expr.body, 10)}"
    return format_expr(expr)


def prop_to_tex(prop: PropExpr, parent_prec: int = 0) -> str:
    if isinstance(prop, PropLit):
        return r"\top" if prop.value else r"\bot"
    if isinstance(prop, PropVar):
        return prop.name.replace("_", r"\_") if len(prop.name) > 2 else prop.name
    if isinstance(prop, Compare):
        rel_map = {
            "eq": "=",
            "ne": r"\neq",
            "lt": "<",
            "le": r"\leq",
            "gt": ">",
            "ge": r"\geq",
        }
        return f"{expr_to_tex(prop.left)} {rel_map.get(prop.op, '=')} {expr_to_tex(prop.right)}"
    if isinstance(prop, InSet):
        return rf"{expr_to_tex(prop.element)} \in {expr_to_tex(prop.set_expr)}"
    if isinstance(prop, PredicateProp):
        args_t = [expr_to_tex(a) for a in prop.args]
        if prop.pred == "subset" and len(args_t) == 2:
            return rf"{args_t[0]} \subseteq {args_t[1]}"
        if prop.pred == "dvd" and len(args_t) == 2:
            return rf"{args_t[0]} \mid {args_t[1]}"
        if prop.pred == "congr_mod" and len(args_t) == 3:
            return rf"{args_t[0]} \equiv {args_t[1]} \pmod{{{args_t[2]}}}"
        if prop.pred == "prime" and len(args_t) == 1:
            return rf"{args_t[0]} \text{{ is prime}}"
        if prop.pred == "even" and len(args_t) == 1:
            return rf"{args_t[0]} \text{{ is even}}"
        if prop.pred == "odd" and len(args_t) == 1:
            return rf"{args_t[0]} \text{{ is odd}}"
        if prop.pred == "continuous" and len(args_t) == 1:
            return rf"{args_t[0]} \text{{ is continuous}}"
        if prop.pred == "is_symmetric" and len(args_t) == 1:
            return rf"{args_t[0]} \text{{ is symmetric}}"
        if prop.pred == "pos_semidef" and len(args_t) == 1:
            return rf"{args_t[0]} \succeq 0"
        if prop.pred.startswith("opaque:"):
            raw = prop.pred.split(":", 1)[1].replace("_", r"\_")
            return rf"\mathsf{{{raw}}}"
        safe = prop.pred.replace("_", r"\_")
        return rf"\mathrm{{{safe}}}({', '.join(args_t)})"
    if isinstance(prop, NotProp):
        return rf"\neg ({prop_to_tex(prop.operand, 30)})"
    if isinstance(prop, LogicOp):
        prec_map = {"iff": 5, "implies": 10, "or": 15, "and": 20}
        op_map = {"iff": r" \iff ", "implies": r" \implies ", "or": r" \lor ", "and": r" \land "}
        p = prec_map.get(prop.op, 10)
        res = f"{prop_to_tex(prop.left, p + 1)}{op_map[prop.op]}{prop_to_tex(prop.right, p)}"
        return f"({res})" if p < parent_prec else res
    if isinstance(prop, Quantifier):
        sym = r"\forall" if prop.quant == "forall" else r"\exists"
        return rf"{sym} {prop.var} \in {type_to_tex(prop.var_type)},\; {prop_to_tex(prop.body, 0)}"
    return format_prop(prop)


# ---------------------------------------------------------------------------
# 2. Controlled Discourse & Mathematical Prose Realization `Generate(m, s)`
# ---------------------------------------------------------------------------


def _type_to_prose_noun(ty: MathType) -> str:
    if ty == NAT:
        return "natural number"
    if ty == INT:
        return "integer"
    if ty == RAT:
        return "rational number"
    if ty == REAL:
        return "real number"
    if ty == COMPLEX:
        return "complex number"
    if ty == PROP:
        return "proposition"
    return f"element of ${type_to_tex(ty)}$"


def realize_binders(binders: list[Binder], style: str = "canonical") -> list[str]:
    """Realize universal binders in either canonical MORPH discourse or mathematical prose."""
    if not binders:
        return []
    # Group consecutive binders of the same type for natural mathematical exposition
    groups: list[tuple[list[str], MathType]] = []
    for b in binders:
        if groups and groups[-1][1] == b.ty:
            groups[-1][0].append(b.name)
        else:
            groups.append(([b.name], b.ty))

    lines: list[str] = []
    for names, ty in groups:
        if style == "canonical":
            lines.append(f"Let {', '.join(names)} in {ty.render_ir()}.")
        else:
            noun = _type_to_prose_noun(ty)
            if len(names) == 1:
                art = "an" if noun[0].lower() in "aeiou" else "a"
                lines.append(f"Let ${names[0]}$ be {art} {noun}.")
            else:
                plural = noun + "s" if not noun.startswith("element") else f"elements of ${type_to_tex(ty)}$"
                joined = ", ".join(f"${n}$" for n in names[:-1]) + f" and ${names[-1]}$"
                lines.append(f"Let {joined} be {plural}.")
    return lines


def realize_prop_controlled(prop: PropExpr) -> str:
    """Realize a `PropExpr` into MORPH's controlled discourse proposition syntax."""
    if isinstance(prop, PropLit):
        return "True" if prop.value else "False"
    if isinstance(prop, PropVar):
        return prop.name
    if isinstance(prop, Compare):
        op_map = {"eq": "=", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
        lhs = format_expr(prop.left).replace("**", "^")
        rhs = format_expr(prop.right).replace("**", "^")
        return f"{lhs} {op_map.get(prop.op, '=')} {rhs}"
    if isinstance(prop, NotProp):
        return f"not ({realize_prop_controlled(prop.operand)})"
    if isinstance(prop, LogicOp):
        if prop.op == "implies":
            return f"implies({realize_prop_controlled(prop.left)}, {realize_prop_controlled(prop.right)})"
        if prop.op == "iff":
            return f"iff({realize_prop_controlled(prop.left)}, {realize_prop_controlled(prop.right)})"
        return f"({realize_prop_controlled(prop.left)}) {prop.op} ({realize_prop_controlled(prop.right)})"
    if isinstance(prop, Quantifier):
        return f"{prop.quant}({prop.var}, {prop.var_type.render_ir()}, {realize_prop_controlled(prop.body)})"
    return format_prop(prop).replace("**", "^")
