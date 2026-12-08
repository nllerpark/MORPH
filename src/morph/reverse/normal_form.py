"""Integer polynomial normal forms and linear difference certificates.

Round 8, Milestone M1 (OB-R6-01): the reusable mathematical reconstruction
engines behind the controlled-discourse chains emitted for the `ring` and
hypothesis-free `omega` certificate families.

Two engines, each with explicit soundness preconditions:

1. **Integer polynomial normal form** (`ring_normal_form_pair`).
   Expressions are interpreted as integer polynomials over their free
   variables; the chain ``L = N``, ``R = N``, therefore ``L = R`` is emitted
   only when both sides normalize to the *same* canonical polynomial ``N``,
   verified coefficient-wise by this module. Lean's `ring` is never invoked
   and no tactic execution is replayed or fabricated.

   Soundness precondition: the ambient type must interpret `+`, `*`, `-`, `^`
   as genuine commutative-ring operations and the integer literals must be
   well-typed there. The decoder enforces this by restricting binder types to
   `Int`, `Rat`, `Real`, `Complex` (or by having no binders at all). `Nat` is
   deliberately excluded: truncated subtraction is *not* ring subtraction, so
   the integer-polynomial interpretation is not a semantic homomorphism there.

   Unsupported constructs (division, non-literal powers, function calls,
   rational literals, finite sums, lambdas) yield `None` — never a fabricated
   normal form. Resource limits bound exponent, total degree, and monomial
   count, so normalization always terminates.

2. **Linear difference certificate** (`linear_difference_certificate`).
   For a hypothesis-free relational goal ``L REL R`` over `Int` binders, the
   difference ``D = R - L`` is normalized; if `D` is the constant `c` and `c`
   satisfies the orientation demanded by `REL`
   (`lt: c > 0`, `le: c >= 0`, `gt: c < 0`, `ge: c <= 0`, `eq: c = 0`,
   `ne: c != 0`), the goal is certified by the difference-certificate rule
   mechanized in `src/lean/MorphArithmetic.lean` (J5 family).

   The certificate is sound but deliberately incomplete: goals whose
   difference is non-constant (e.g. ``2*n + 1 != 4*n``, `D = 2*n - 1`, which
   is never zero on the integers) honestly yield `None` instead of attempting
   a general decision procedure. `Nat` binders are excluded for M1 (truncated
   subtraction makes the emitted ``R - L = c`` claim unprovable by the forward
   `ring` discharge); ground (binder-free) goals are discharged by the
   computational-certificate branch instead.

Every emitted claim is independently kernel-checked by the round-trip; these
engines only guarantee that the *mathematical content* of the claims is
computed, not that a particular tactic produced them.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable

from ..ast_nodes import (
    BinOp,
    Binder,
    BoolLit,
    CallExpr,
    Compare,
    Expr,
    FinSumExpr,
    IntLit,
    LambdaExpr,
    RatLit,
    UnaryOp,
    Var,
    format_expr,
)
from ..types import COMPLEX, INT, RAT, REAL

# ---------------------------------------------------------------------------
# Resource limits (normalization always terminates; beyond these the input is
# honestly reported as unsupported rather than approximated).
# ---------------------------------------------------------------------------

_MAX_EXPONENT = 32
_MAX_TOTAL_DEGREE = 64
_MAX_MONOMIALS = 256

# Binder types whose arithmetic is a genuine commutative-ring interpretation of
# the integer-polynomial semantics (Nat deliberately excluded: truncated
# subtraction is not ring subtraction).
_RING_BINDER_TYPES = (INT, RAT, REAL, COMPLEX)

# Monomials are tuples of (variable, exponent) pairs, exponent >= 1, sorted by
# variable name. Polynomials are dicts monomial -> nonzero integer coefficient.
Monomial = tuple[tuple[str, int], ...]
Poly = dict[Monomial, int]


class _Unsupported(Exception):
    """Internal signal: this expression is outside the certified fragment."""


# ---------------------------------------------------------------------------
# Polynomial arithmetic over the integers
# ---------------------------------------------------------------------------


def _clean(poly: Poly) -> Poly:
    return {m: c for m, c in poly.items() if c != 0}


def _degree(poly: Poly) -> int:
    return max((sum(e for _, e in m) for m in poly), default=0)


def _check_resources(poly: Poly) -> Poly:
    if len(poly) > _MAX_MONOMIALS:
        raise _Unsupported("monomial count exceeds certified resource limit")
    if _degree(poly) > _MAX_TOTAL_DEGREE:
        raise _Unsupported("total degree exceeds certified resource limit")
    return poly


def _poly_scale(poly: Poly, k: int) -> Poly:
    if k == 0:
        return {}
    return _clean({m: c * k for m, c in poly.items()})


def _poly_add(poly: Poly, other: Poly) -> Poly:
    out: Poly = dict(poly)
    for m, c in other.items():
        out[m] = out.get(m, 0) + c
    return _check_resources(_clean(out))


def _poly_mul(poly: Poly, other: Poly) -> Poly:
    if not poly or not other:
        return {}
    out: Poly = {}
    for m1, c1 in poly.items():
        for m2, c2 in other.items():
            merged: dict[str, int] = {}
            for v, e in m1:
                merged[v] = merged.get(v, 0) + e
            for v, e in m2:
                merged[v] = merged.get(v, 0) + e
            mono: Monomial = tuple(
                sorted((v, e) for v, e in merged.items() if e > 0)
            )
            out[mono] = out.get(mono, 0) + c1 * c2
    return _check_resources(_clean(out))


def _poly_sub(poly: Poly, other: Poly) -> Poly:
    return _poly_add(poly, _poly_scale(other, -1))


def _poly_pow(poly: Poly, exponent: int) -> Poly:
    if exponent < 0:
        raise _Unsupported("negative exponent outside certified fragment")
    result: Poly = {(): 1}
    base = poly
    e = exponent
    while e > 0:
        if e & 1:
            result = _poly_mul(result, base)
        e >>= 1
        if e > 0:
            base = _poly_mul(base, base)
    return result


def polynomial_of(expr: Expr) -> Poly | None:
    """Integer polynomial normal form of `expr`, or `None` if unsupported.

    Supported: integer literals, variables, unary negation, `+`, `-`, `*`, and
    `^` with a literal exponent in `[0, _MAX_EXPONENT]`. Everything else
    (division, rational literals, booleans, calls, lambdas, finite sums,
    non-literal or out-of-range exponents) is honestly unsupported.
    """
    try:
        return _check_resources(_poly_of(expr))
    except (_Unsupported, RecursionError):
        return None


def _poly_of(expr: Expr) -> Poly:
    if isinstance(expr, IntLit):
        return {(): expr.value}
    if isinstance(expr, Var):
        return {((expr.name, 1),): 1}
    if isinstance(expr, UnaryOp):
        if expr.op != "neg":
            raise _Unsupported(f"unary operator '{expr.op}' outside certified fragment")
        return _poly_scale(_poly_of(expr.operand), -1)
    if isinstance(expr, BinOp):
        if expr.op == "add":
            return _poly_add(_poly_of(expr.left), _poly_of(expr.right))
        if expr.op == "sub":
            return _poly_sub(_poly_of(expr.left), _poly_of(expr.right))
        if expr.op == "mul":
            return _poly_mul(_poly_of(expr.left), _poly_of(expr.right))
        if expr.op == "pow":
            if not isinstance(expr.right, IntLit):
                raise _Unsupported("non-literal exponent outside certified fragment")
            if expr.right.value < 0 or expr.right.value > _MAX_EXPONENT:
                raise _Unsupported("exponent outside certified resource limit")
            return _poly_pow(_poly_of(expr.left), expr.right.value)
        raise _Unsupported(f"operator '{expr.op}' outside certified fragment")
    raise _Unsupported(
        f"expression kind '{type(expr).__name__}' outside certified fragment"
    )


# ---------------------------------------------------------------------------
# Canonical rendering (controlled discourse syntax, re-parsable by the forward
# frontend; `+`/`-`/`*`/`^`/parentheses/integer literals only)
# ---------------------------------------------------------------------------


def _render_monomial(mono: Monomial) -> str:
    parts: list[str] = []
    for var, exp in mono:
        parts.append(var if exp == 1 else f"{var} ^ {exp}")
    return " * ".join(parts)


def _canonical_order(poly: Poly) -> list[tuple[int, Monomial]]:
    """Sort (coefficient, monomial) pairs by total degree (descending), then
    variable names (ascending) — the canonical rendering order."""
    return sorted(
        ((c, m) for m, c in poly.items()),
        key=lambda cm: (-sum(e for _, e in cm[1]), tuple(v for v, _ in cm[1])),
    )


def render_polynomial(poly: Poly) -> str:
    items = [(c, m) for c, m in _canonical_order(poly) if c != 0]
    if not items:
        return "0"
    parts: list[str] = []
    for idx, (coeff, mono) in enumerate(items):
        magnitude = abs(coeff)
        body = _render_monomial(mono)
        if not body:
            mag = str(magnitude)
        elif magnitude == 1:
            mag = body
        else:
            mag = f"{magnitude} * {body}"
        if idx == 0:
            parts.append(f"(-{mag})" if coeff < 0 else mag)
        else:
            parts.append((" + " if coeff > 0 else " - ") + mag)
    return "".join(parts)


# ---------------------------------------------------------------------------
# Engine 1: ring normal-form pair certificate
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PolynomialNormalForm:
    """Certified pair-normalization data for one equation `L = R`.

    `lhs`, `rhs`, and `normal_form` are canonical renderings; `terms` records
    the exact monomial/integer-coefficient content of `normal_form` in
    canonical order, so the certificate is auditable independently of the
    rendered strings. The pair is only constructed when both sides normalize
    to the *same* polynomial (coefficients compared exactly).
    """

    lhs: str
    rhs: str
    normal_form: str
    terms: tuple[tuple[int, tuple[tuple[str, int], ...]], ...]

    def to_dict(self) -> dict:
        return {
            "lhs": self.lhs,
            "rhs": self.rhs,
            "normal_form": self.normal_form,
            "terms": [
                {"coefficient": coeff, "monomial": [[v, e] for v, e in mono]}
                for coeff, mono in self.terms
            ],
        }


def ring_normal_form_pair(lhs: Expr, rhs: Expr) -> PolynomialNormalForm | None:
    """Normalized pair certificate for `lhs = rhs`, or `None` if unsupported.

    Returns a certificate only when both sides are supported expressions whose
    integer polynomial normal forms are *identical* (exact coefficient
    comparison). Callers must additionally enforce the binder-type soundness
    precondition via `ring_binder_types_supported`.
    """
    try:
        pl = polynomial_of(lhs)
        if pl is None:
            return None
        pr = polynomial_of(rhs)
        if pr is None:
            return None
        if pl != pr:
            return None
    except (_Unsupported, RecursionError):
        return None
    return PolynomialNormalForm(
        lhs=format_expr(lhs),
        rhs=format_expr(rhs),
        normal_form=render_polynomial(pl),
        terms=tuple(_canonical_order(pl)),
    )


def ring_binder_types_supported(binders: list[Binder]) -> bool:
    """Soundness precondition for ring chain emission (see module docstring).

    Every binder must range over a genuine commutative-ring type (`Int`,
    `Rat`, `Real`, `Complex`). Zero binders (ground goals) are accepted: the
    integer literals of a kernel-verified declaration are well-typed there by
    construction, and the round-trip kernel check remains the final arbiter.
    """
    return all(b.ty in _RING_BINDER_TYPES for b in binders)


def render_ring_lhs_claim(nform: PolynomialNormalForm) -> str:
    """Canonical claim string for the left normal step `L = N`."""
    return f"{nform.lhs} = {nform.normal_form}"


def render_ring_rhs_claim(nform: PolynomialNormalForm) -> str:
    """Canonical claim string for the right normal step `R = N`."""
    return f"{nform.rhs} = {nform.normal_form}"


# ---------------------------------------------------------------------------
# Engine 2: linear difference certificate (hypothesis-free omega family)
# ---------------------------------------------------------------------------

_ORIENTATION_CHECKS: dict[str, Callable[[int], bool]] = {
    "lt": lambda c: c > 0,
    "le": lambda c: c >= 0,
    "gt": lambda c: c < 0,
    "ge": lambda c: c <= 0,
    "eq": lambda c: c == 0,
    "ne": lambda c: c != 0,
}


@dataclass(frozen=True)
class DifferenceCertificate:
    """Certified constant-difference data for one relational goal `L REL R`.

    `difference` is `c = R - L` (as an integer polynomial difference, constant
    by construction); `relation` is the goal's relational operator. Soundness
    requires the orientation check `c REL 0`-style condition recorded in
    `_ORIENTATION_CHECKS`, mechanized per operator by the J5 family in
    `src/lean/MorphArithmetic.lean`.
    """

    lhs: str
    rhs: str
    relation: str
    difference: int

    def to_dict(self) -> dict:
        return {
            "lhs": self.lhs,
            "rhs": self.rhs,
            "relation": self.relation,
            "difference": self.difference,
        }


def render_difference_claim(cert: DifferenceCertificate) -> str:
    """Canonical claim string for the difference step `(R - L) = c`."""
    return f"({cert.rhs} - {cert.lhs}) = {cert.difference}"


def linear_difference_certificate(
    concl: Compare, binders: list[Binder]
) -> DifferenceCertificate | None:
    """Constant-difference certificate for `L REL R`, or `None` if unavailable.

    Guards (all required): at least one binder, every binder of type `Int`,
    both sides supported polynomial expressions, difference constant, and the
    constant satisfying the relation's orientation. `None` means "no
    certificate", never "the goal is false" — the certificate is sound but
    incomplete by design (see module docstring).
    """
    if concl.op not in _ORIENTATION_CHECKS:
        return None
    if not binders:
        return None
    if any(b.ty != INT for b in binders):
        return None
    try:
        pl = polynomial_of(concl.left)
        if pl is None:
            return None
        pr = polynomial_of(concl.right)
        if pr is None:
            return None
        diff = _poly_sub(pr, pl)
        if any(mono for mono in diff):  # non-constant monomial present
            return None
        c = diff.get((), 0)
    except (_Unsupported, RecursionError):
        return None
    if not _ORIENTATION_CHECKS[concl.op](c):
        return None
    return DifferenceCertificate(
        lhs=format_expr(concl.left),
        rhs=format_expr(concl.right),
        relation=concl.op,
        difference=c,
    )
