"""Capture-avoiding named substitution over MORPH semantic ASTs.

Binding-aware replacement `expr[x := e]` / `prop[x := e]` on the shared
semantic representation (`src/morph/ast_nodes.py`).

Guarantees
----------
1. **Capture avoidance.** When a binder's variable would capture a free
   variable of the replacement, the binder is renamed to a deterministic
   fresh name before recursing, so the result is alpha-equivalent to the
   genuine mathematical substitution instance.
2. **Identities on closed replacements.** Substituting a closed term (numeral,
   closed arithmetic expression) never renames anything: numerals have no free
   variables.
3. **Compositionality.** Substitution commutes with every AST constructor;
   leaves other than `Var(name)` are structurally rebuilt.

Primary consumer: the reverse compiler instantiates an extracted `Nat.rec`
motive (`motive 0`, `motive k`, `motive (k + 1)`) to recover the genuine base
and inductive-step propositions of a structural-induction proof (Round 8 M2,
OB-R6-02). The Lean kernel remains the final arbiter of the reconstructed
proof; this module only guarantees the substitution instances are computed
without variable capture.
"""

from __future__ import annotations

import re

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
)
from ..types import MathType


class SubstitutionUnsupported(Exception):
    """Raised when a sound substitution instance is not expressible.

    The semantic AST stores mathematical types as `MathType` structures whose
    internal `Expr` fields are not traversed by named substitution. If a binder
    type mentions the substituted name, the honest response is to refuse
    (callers fall back to disclosure), never to emit a silently wrong instance.
    """


def type_mentions_name(ty: MathType, name: str) -> bool:
    """Conservative word-boundary scan of a rendered `MathType` for `name`."""
    return re.search(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])", ty.render_ir()) is not None


def free_vars_expr(expr: Expr) -> set[str]:
    """Free variables of an `Expr` (bound variables of nested binders excluded)."""
    if isinstance(expr, Var):
        return {expr.name}
    if isinstance(expr, (IntLit, RatLit, BoolLit)):
        return set()
    if isinstance(expr, UnaryOp):
        return free_vars_expr(expr.operand)
    if isinstance(expr, BinOp):
        return free_vars_expr(expr.left) | free_vars_expr(expr.right)
    if isinstance(expr, CallExpr):
        out: set[str] = set()
        for a in expr.args:
            out |= free_vars_expr(a)
        return out
    if isinstance(expr, LambdaExpr):
        return free_vars_expr(expr.body) - {expr.var}
    if isinstance(expr, FinSumExpr):
        out = free_vars_expr(expr.lower) | free_vars_expr(expr.upper)
        out |= free_vars_expr(expr.body) - {expr.var}
        return out
    return set()


def free_vars_prop(prop: PropExpr) -> set[str]:
    """Free variables of a `PropExpr` (bound quantifier variables excluded)."""
    if isinstance(prop, PropVar):
        return {prop.name}
    if isinstance(prop, PropLit):
        return set()
    if isinstance(prop, Compare):
        return free_vars_expr(prop.left) | free_vars_expr(prop.right)
    if isinstance(prop, InSet):
        return free_vars_expr(prop.element) | free_vars_expr(prop.set_expr)
    if isinstance(prop, PredicateProp):
        out: set[str] = set()
        for a in prop.args:
            out |= free_vars_expr(a)
        return out
    if isinstance(prop, NotProp):
        return free_vars_prop(prop.operand)
    if isinstance(prop, LogicOp):
        return free_vars_prop(prop.left) | free_vars_prop(prop.right)
    if isinstance(prop, Quantifier):
        return free_vars_prop(prop.body) - {prop.var}
    return set()


def _fresh_name(base: str, taken: set[str]) -> str:
    """Deterministic fresh name: `base`, `base_`, `base__`, ... not in `taken`."""
    candidate = base
    while candidate in taken:
        candidate += "_"
    return candidate


def subst_expr(expr: Expr, name: str, replacement: Expr) -> Expr:
    """Capture-avoiding `expr[name := replacement]`."""
    if isinstance(expr, Var):
        return replacement if expr.name == name else expr
    if isinstance(expr, (IntLit, RatLit, BoolLit)):
        return expr
    if isinstance(expr, UnaryOp):
        return UnaryOp(expr.op, subst_expr(expr.operand, name, replacement))
    if isinstance(expr, BinOp):
        return BinOp(
            expr.op,
            subst_expr(expr.left, name, replacement),
            subst_expr(expr.right, name, replacement),
        )
    if isinstance(expr, CallExpr):
        return CallExpr(expr.func, tuple(subst_expr(a, name, replacement) for a in expr.args))
    if isinstance(expr, LambdaExpr):
        if expr.var == name:
            return expr  # shadowed: occurrence of the substituted name is bound here
        if expr.var_type is not None and type_mentions_name(expr.var_type, name):
            raise SubstitutionUnsupported(f"binder type of `{expr.var}` mentions `{name}`")
        if expr.var in free_vars_expr(replacement):
            fresh = _fresh_name(expr.var, free_vars_expr(replacement) | {expr.var})
            body = subst_expr(expr.body, expr.var, Var(fresh))
            return LambdaExpr(fresh, subst_expr(body, name, replacement), expr.var_type)
        return LambdaExpr(expr.var, subst_expr(expr.body, name, replacement), expr.var_type)
    if isinstance(expr, FinSumExpr):
        if expr.var == name:
            return expr
        if expr.var in free_vars_expr(replacement):
            fresh = _fresh_name(expr.var, free_vars_expr(replacement) | {expr.var})
            lower = subst_expr(expr.lower, name, replacement)
            upper = subst_expr(expr.upper, name, replacement)
            body = subst_expr(expr.body, expr.var, Var(fresh))
            body = subst_expr(body, name, replacement)
            return FinSumExpr(fresh, lower, upper, body, expr.exclusive_upper)
        return FinSumExpr(
            expr.var,
            subst_expr(expr.lower, name, replacement),
            subst_expr(expr.upper, name, replacement),
            subst_expr(expr.body, name, replacement),
            expr.exclusive_upper,
        )
    return expr


def subst_prop(prop: PropExpr, name: str, replacement: Expr) -> PropExpr:
    """Capture-avoiding `prop[name := replacement]`."""
    if isinstance(prop, PropVar):
        return prop
    if isinstance(prop, PropLit):
        return prop
    if isinstance(prop, Compare):
        return Compare(
            prop.op,
            subst_expr(prop.left, name, replacement),
            subst_expr(prop.right, name, replacement),
        )
    if isinstance(prop, InSet):
        return InSet(
            subst_expr(prop.element, name, replacement),
            subst_expr(prop.set_expr, name, replacement),
        )
    if isinstance(prop, PredicateProp):
        return PredicateProp(prop.pred, tuple(subst_expr(a, name, replacement) for a in prop.args))
    if isinstance(prop, NotProp):
        return NotProp(subst_prop(prop.operand, name, replacement))
    if isinstance(prop, LogicOp):
        return LogicOp(prop.op, subst_prop(prop.left, name, replacement), subst_prop(prop.right, name, replacement))
    if isinstance(prop, Quantifier):
        if prop.var == name:
            return prop  # shadowed occurrence stays bound
        if type_mentions_name(prop.var_type, name):
            raise SubstitutionUnsupported(f"quantifier type of `{prop.var}` mentions `{name}`")
        if prop.var in free_vars_expr(replacement):
            fresh = _fresh_name(prop.var, free_vars_expr(replacement) | {prop.var})
            body = subst_prop(prop.body, prop.var, Var(fresh))
            body = subst_prop(body, name, replacement)
            return Quantifier(prop.quant, fresh, prop.var_type, body)
        return Quantifier(prop.quant, prop.var, prop.var_type, subst_prop(prop.body, name, replacement))
    return prop
