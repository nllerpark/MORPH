"""Montague Compositional Semantics, Quantifier Scope Disambiguation & Shared Normal Form.

Implements:
1. Simple typed lambda calculus (`SemType`, `SemTerm`) with capture-avoiding substitution
   and beta-reduction (`beta_reduce`).
2. Strict compositional translation `ast_to_semterm` mapping `Expr`/`PropExpr` ASTs from
   ANY MORPH frontend (Python, TeX, Discourse) into a shared Montague semantic normal form.
3. Quantifier scope ambiguity detector & enumerator (`detect_quantifier_ambiguity`):
   detects ambiguous natural-language quantifier orders (e.g., `"every x ... some y ..."`)
   and returns explicit alternative readings rather than silently choosing one.
4. Runtime compositionality verifier `verify_compositionality` confirming
   `denote(compose(a, b)) == semanticCompose(denote(a), denote(b))`.
"""

from __future__ import annotations

import hashlib
import json
import re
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
    alpha_canonical_prop,
    format_prop,
    normalize_prop,
)


# ---------------------------------------------------------------------------
# 1. Montague Semantic Types (`e`, `t`, `τ → σ`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SemType:
    kind: str  # "entity" | "prop" | "arrow"
    domain: SemType | None = None
    codomain: SemType | None = None
    sort: str = ""  # optional sort tag e.g. "Real", "Int", "Nat"

    def render(self) -> str:
        if self.kind == "entity":
            return f"e[{self.sort}]" if self.sort else "e"
        if self.kind == "prop":
            return "t"
        return f"({self.domain.render()} -> {self.codomain.render()})"  # type: ignore[union-attr]


SEM_E = SemType("entity")
SEM_T = SemType("prop")


def sem_arrow(dom: SemType, cod: SemType) -> SemType:
    return SemType("arrow", domain=dom, codomain=cod)


# ---------------------------------------------------------------------------
# 2. Typed Lambda-Calculus Semantic Terms
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SemTerm:
    """Base class for Montague typed semantic lambda terms."""

    def render(self) -> str:
        raise NotImplementedError

    def to_dict(self) -> dict[str, Any]:
        raise NotImplementedError


@dataclass(frozen=True)
class SemVar(SemTerm):
    name: str
    ty: SemType = SEM_E

    def render(self) -> str:
        return self.name

    def to_dict(self) -> dict[str, Any]:
        return {"k": "var", "n": self.name, "ty": self.ty.render()}


@dataclass(frozen=True)
class SemConst(SemTerm):
    symbol: str
    ty: SemType = SEM_E

    def render(self) -> str:
        return self.symbol

    def to_dict(self) -> dict[str, Any]:
        return {"k": "const", "s": self.symbol, "ty": self.ty.render()}


@dataclass(frozen=True)
class SemLam(SemTerm):
    var: str
    var_type: SemType
    body: SemTerm

    def render(self) -> str:
        return f"(λ{self.var}:{self.var_type.render()}. {self.body.render()})"

    def to_dict(self) -> dict[str, Any]:
        return {"k": "lam", "v": self.var, "ty": self.var_type.render(), "b": self.body.to_dict()}


@dataclass(frozen=True)
class SemApp(SemTerm):
    func: SemTerm
    arg: SemTerm

    def render(self) -> str:
        return f"({self.func.render()} {self.arg.render()})"

    def to_dict(self) -> dict[str, Any]:
        return {"k": "app", "f": self.func.to_dict(), "a": self.arg.to_dict()}


@dataclass(frozen=True)
class SemQuant(SemTerm):
    quant: str  # "forall" | "exists"
    var: str
    var_type: SemType
    body: SemTerm

    def render(self) -> str:
        sym = "∀" if self.quant == "forall" else "∃"
        return f"({sym}{self.var}:{self.var_type.render()}. {self.body.render()})"

    def to_dict(self) -> dict[str, Any]:
        return {"k": "quant", "q": self.quant, "v": self.var, "ty": self.var_type.render(), "b": self.body.to_dict()}


@dataclass(frozen=True)
class SemConnective(SemTerm):
    op: str  # "not" | "and" | "or" | "implies" | "iff" | "eq" | "lt" | "le" | "gt" | "ge" | "ne"
    args: tuple[SemTerm, ...]

    def render(self) -> str:
        if len(self.args) == 1:
            return f"({self.op} {self.args[0].render()})"
        return f"({self.op} {' '.join(a.render() for a in self.args)})"

    def to_dict(self) -> dict[str, Any]:
        return {"k": "conn", "op": self.op, "args": [a.to_dict() for a in self.args]}


# ---------------------------------------------------------------------------
# 3. Capture-Avoiding Substitution & Beta-Reduction
# ---------------------------------------------------------------------------


def free_vars(term: SemTerm) -> set[str]:
    if isinstance(term, SemVar):
        return {term.name}
    if isinstance(term, SemConst):
        return set()
    if isinstance(term, SemLam):
        return free_vars(term.body) - {term.var}
    if isinstance(term, SemQuant):
        return free_vars(term.body) - {term.var}
    if isinstance(term, SemApp):
        return free_vars(term.func) | free_vars(term.arg)
    if isinstance(term, SemConnective):
        out: set[str] = set()
        for a in term.args:
            out |= free_vars(a)
        return out
    return set()


def _fresh_var(base: str, avoid: set[str]) -> str:
    idx = 0
    cand = f"{base}_{idx}"
    while cand in avoid:
        idx += 1
        cand = f"{base}_{idx}"
    return cand


def substitute(term: SemTerm, target: str, replacement: SemTerm) -> SemTerm:
    """Capture-avoiding substitution `term[target := replacement]`."""
    if isinstance(term, SemVar):
        return replacement if term.name == target else term
    if isinstance(term, SemConst):
        return term
    if isinstance(term, SemApp):
        return SemApp(substitute(term.func, target, replacement), substitute(term.arg, target, replacement))
    if isinstance(term, SemConnective):
        return SemConnective(term.op, tuple(substitute(a, target, replacement) for a in term.args))
    if isinstance(term, (SemLam, SemQuant)):
        if term.var == target:
            return term
        fv_rep = free_vars(replacement)
        if term.var in fv_rep:
            avoid = fv_rep | free_vars(term.body) | {target}
            nv = _fresh_var(term.var, avoid)
            renamed_body = substitute(term.body, term.var, SemVar(nv, term.var_type))
            new_body = substitute(renamed_body, target, replacement)
            if isinstance(term, SemLam):
                return SemLam(nv, term.var_type, new_body)
            return SemQuant(term.quant, nv, term.var_type, new_body)
        new_body = substitute(term.body, target, replacement)
        if isinstance(term, SemLam):
            return SemLam(term.var, term.var_type, new_body)
        return SemQuant(term.quant, term.var, term.var_type, new_body)
    return term


def beta_reduce(term: SemTerm, max_steps: int = 64) -> SemTerm:
    """Normal-order beta-reduction with bounded steps."""
    cur = term
    for _ in range(max_steps):
        nxt = _beta_step(cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


def _beta_step(term: SemTerm) -> SemTerm:
    if isinstance(term, SemApp):
        if isinstance(term.func, SemLam):
            return substitute(term.func.body, term.func.var, term.arg)
        nf = _beta_step(term.func)
        if nf != term.func:
            return SemApp(nf, term.arg)
        return SemApp(term.func, _beta_step(term.arg))
    if isinstance(term, SemLam):
        return SemLam(term.var, term.var_type, _beta_step(term.body))
    if isinstance(term, SemQuant):
        return SemQuant(term.quant, term.var, term.var_type, _beta_step(term.body))
    if isinstance(term, SemConnective):
        return SemConnective(term.op, tuple(_beta_step(a) for a in term.args))
    return term


def alpha_canonical_semterm(term: SemTerm, env: dict[str, str] | None = None, depth: int = 0) -> SemTerm:
    """Alpha-normalize bound variables to canonical De Bruijn-indexed names `b0, b1, ...`."""
    mapping = dict(env or {})
    if isinstance(term, SemVar):
        return SemVar(mapping.get(term.name, term.name), term.ty)
    if isinstance(term, SemConst):
        return term
    if isinstance(term, SemApp):
        return SemApp(
            alpha_canonical_semterm(term.func, mapping, depth),
            alpha_canonical_semterm(term.arg, mapping, depth),
        )
    if isinstance(term, SemConnective):
        return SemConnective(
            term.op,
            tuple(alpha_canonical_semterm(a, mapping, depth) for a in term.args),
        )
    if isinstance(term, SemLam):
        cname = f"b{depth}"
        new_map = dict(mapping)
        new_map[term.var] = cname
        return SemLam(cname, term.var_type, alpha_canonical_semterm(term.body, new_map, depth + 1))
    if isinstance(term, SemQuant):
        cname = f"b{depth}"
        new_map = dict(mapping)
        new_map[term.var] = cname
        return SemQuant(term.quant, cname, term.var_type, alpha_canonical_semterm(term.body, new_map, depth + 1))
    return term


# ---------------------------------------------------------------------------
# 4. Compositional AST -> Montague Semantic Term Translation
# ---------------------------------------------------------------------------


def expr_to_semterm(expr: Expr) -> SemTerm:
    """Strictly compositional denotation of mathematical terms."""
    if isinstance(expr, IntLit):
        return SemConst(f"int:{expr.value}", SemType("entity", sort="Int"))
    if isinstance(expr, RatLit):
        return SemConst(f"rat:{expr.num}/{expr.den}", SemType("entity", sort="Rat"))
    if isinstance(expr, BoolLit):
        return SemConst(f"bool:{expr.value}", SemType("entity", sort="Bool"))
    if isinstance(expr, Var):
        sort = expr.ty.render_ir() if expr.ty is not None else ""
        return SemVar(expr.name, SemType("entity", sort=sort))
    if isinstance(expr, UnaryOp):
        return SemApp(SemConst(f"op:{expr.op}", sem_arrow(SEM_E, SEM_E)), expr_to_semterm(expr.operand))
    if isinstance(expr, BinOp):
        op_const = SemConst(f"bin:{expr.op}", sem_arrow(SEM_E, sem_arrow(SEM_E, SEM_E)))
        return SemApp(SemApp(op_const, expr_to_semterm(expr.left)), expr_to_semterm(expr.right))
    if isinstance(expr, CallExpr):
        cur: SemTerm = SemConst(f"fn:{expr.func}")
        for a in expr.args:
            cur = SemApp(cur, expr_to_semterm(a))
        return cur
    if isinstance(expr, LambdaExpr):
        vsort = expr.var_type.render_ir() if expr.var_type else ""
        return SemLam(expr.var, SemType("entity", sort=vsort), expr_to_semterm(expr.body))
    if isinstance(expr, FinSumExpr):
        body_lam = SemLam(expr.var, SemType("entity", sort="Nat"), expr_to_semterm(expr.body))
        op = "finsum_excl" if expr.exclusive_upper else "finsum_incl"
        return SemApp(
            SemApp(SemApp(SemConst(op), expr_to_semterm(expr.lower)), expr_to_semterm(expr.upper)),
            body_lam,
        )
    return SemConst(f"unknown_expr:{type(expr).__name__}")


def ast_to_semterm(prop: PropExpr) -> SemTerm:
    """Strictly compositional Montague denotation of mathematical propositions."""
    if isinstance(prop, PropLit):
        return SemConst("True" if prop.value else "False", SEM_T)
    if isinstance(prop, PropVar):
        return SemVar(prop.name, SEM_T)
    if isinstance(prop, Compare):
        return SemConnective(prop.op, (expr_to_semterm(prop.left), expr_to_semterm(prop.right)))
    if isinstance(prop, InSet):
        return SemConnective("in_set", (expr_to_semterm(prop.element), expr_to_semterm(prop.set_expr)))
    if isinstance(prop, PredicateProp):
        return SemConnective(f"pred:{prop.pred}", tuple(expr_to_semterm(a) for a in prop.args))
    if isinstance(prop, NotProp):
        return SemConnective("not", (ast_to_semterm(prop.operand),))
    if isinstance(prop, LogicOp):
        return SemConnective(prop.op, (ast_to_semterm(prop.left), ast_to_semterm(prop.right)))
    if isinstance(prop, Quantifier):
        vty = SemType("entity", sort=prop.var_type.render_ir())
        return SemQuant(prop.quant, prop.var, vty, ast_to_semterm(prop.body))
    return SemConst(f"unknown_prop:{type(prop).__name__}", SEM_T)


def semantic_normal_form(prop: PropExpr) -> tuple[SemTerm, str]:
    """Compute canonical alpha-normalized Montague semantic normal form and SHA-256 digest.

    Two propositions from Python, TeX, or Discourse that express the same mathematical
    proposition (up to alpha-renaming and canonical comparison orientation) produce the
    EXACT same semantic normal form and digest.
    """
    norm_prop = alpha_canonical_prop(normalize_prop(prop))
    sem = alpha_canonical_semterm(beta_reduce(ast_to_semterm(norm_prop)))
    payload = json.dumps(sem.to_dict(), sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]
    return sem, digest


def verify_compositionality(
    op_name: str,
    left: PropExpr,
    right: PropExpr,
) -> bool:
    """Verify strict Montague compositionality:
    `denote(LogicOp(op, a, b)) == SemConnective(op, (denote(a), denote(b)))`.
    """
    composed_ast = LogicOp(op_name, left, right)
    lhs = ast_to_semterm(composed_ast)
    rhs = SemConnective(op_name, (ast_to_semterm(left), ast_to_semterm(right)))
    return lhs == rhs


# ---------------------------------------------------------------------------
# 5. Quantifier Scope Ambiguity Enumeration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class QuantifierReading:
    """One candidate scoping of a natural-language quantified proposition."""

    reading_id: str
    order_description: str
    sem_term: SemTerm

    def to_dict(self) -> dict[str, Any]:
        return {
            "reading_id": self.reading_id,
            "order_description": self.order_description,
            "sem_term": self.sem_term.render(),
        }


@dataclass
class CompositionalSemanticsReport:
    """Summary of compositional semantic analysis & ambiguity detection."""

    ambiguous: bool
    readings: list[QuantifierReading] = field(default_factory=list)
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "ambiguous": self.ambiguous,
            "num_readings": len(self.readings),
            "reason": self.reason,
            "readings": [r.to_dict() for r in self.readings],
        }


def detect_quantifier_ambiguity(sentence: str) -> CompositionalSemanticsReport:
    """Detect natural-language quantifier scope ambiguities without silently guessing.

    Examples flagged as ambiguous:
    - "for every x in Real, P(x, y) holds for some y in Real" (trailing existential quantifier)
    - "every x satisfies x < y for some y" (mixed inline universal/existential without explicit prefix)
    - "there is some y for every x such that ..." (inverted English quantifier phrase)

    Unambiguous prefix forms like:
    - "forall x : Real, exists y : Real, x < y"
    - "for every x in Real, there exists y in Real such that x < y"
    yield a single deterministic reading (`ambiguous=False`).
    """
    s = sentence.strip()

    # Case 1: Trailing existential after universal ("for every/all x ... for some y")
    m = re.match(
        r"^(?:for\s+(?:every|all)\s+|every\s+)([A-Za-z_][A-Za-z0-9_]*)(?:\s+in\s+([A-Za-z]+))?,?\s+(.+?)\s+for\s+some\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s+in\s+([A-Za-z]+))?\.?$",
        s,
        re.IGNORECASE,
    )
    if m:
        x, tx, body_txt, y, ty = m.group(1), m.group(2) or "Real", m.group(3).strip(), m.group(4), m.group(5) or "Real"
        tx_t = SemType("entity", sort=tx)
        ty_t = SemType("entity", sort=ty)
        body = SemConst(f"pred[{body_txt}]", SEM_T)
        r1 = SemQuant("forall", x, tx_t, SemQuant("exists", y, ty_t, body))
        r2 = SemQuant("exists", y, ty_t, SemQuant("forall", x, tx_t, body))
        return CompositionalSemanticsReport(
            ambiguous=True,
            readings=[
                QuantifierReading("R1_surface_scope", f"∀{x}:{tx}. ∃{y}:{ty}. ({body_txt})", r1),
                QuantifierReading("R2_inverse_scope", f"∃{y}:{ty}. ∀{x}:{tx}. ({body_txt})", r2),
            ],
            reason=f"Trailing quantifier `for some {y}` creates genuine ∀/∃ scope ambiguity with `for every {x}`.",
        )

    # Case 2: Trailing universal after existential ("there exists y ... for every x")
    m = re.match(
        r"^(?:there\s+exists?\s+|for\s+some\s+)([A-Za-z_][A-Za-z0-9_]*)(?:\s+in\s+([A-Za-z]+))?,?\s+(.+?)\s+for\s+(?:every|all)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s+in\s+([A-Za-z]+))?\.?$",
        s,
        re.IGNORECASE,
    )
    if m:
        y, ty, body_txt, x, tx = m.group(1), m.group(2) or "Real", m.group(3).strip(), m.group(4), m.group(5) or "Real"
        tx_t = SemType("entity", sort=tx)
        ty_t = SemType("entity", sort=ty)
        body = SemConst(f"pred[{body_txt}]", SEM_T)
        r1 = SemQuant("exists", y, ty_t, SemQuant("forall", x, tx_t, body))
        r2 = SemQuant("forall", x, tx_t, SemQuant("exists", y, ty_t, body))
        return CompositionalSemanticsReport(
            ambiguous=True,
            readings=[
                QuantifierReading("R1_wide_exists", f"∃{y}:{ty}. ∀{x}:{tx}. ({body_txt})", r1),
                QuantifierReading("R2_wide_forall", f"∀{x}:{tx}. ∃{y}:{ty}. ({body_txt})", r2),
            ],
            reason=f"Trailing quantifier `for every {x}` creates genuine ∃/∀ scope ambiguity with `exists {y}`.",
        )

    # Case 3: Unparenthesized mixed boolean connectives ("P and Q or R", "P or Q implies R")
    if (
        re.search(r"\b(and|or)\b", s, re.IGNORECASE)
        and re.search(r"\b(or|implies)\b", s, re.IGNORECASE)
        and "(" not in s
        and not re.match(r"^(?:Theorem|Let|Assume|Goal|Since|By|Therefore|Consider|Case|QED)\b", s)
    ):
        parts = re.split(r"\s+(and|or|implies)\s+", s.rstrip("."), flags=re.IGNORECASE)
        if len(parts) == 5 and parts[1].lower() != parts[3].lower():
            p1, c1, p2, c2, p3 = parts
            t1, t2, t3 = SemVar(p1.strip(), SEM_T), SemVar(p2.strip(), SEM_T), SemVar(p3.strip(), SEM_T)
            left_assoc = SemConnective(c2.lower(), (SemConnective(c1.lower(), (t1, t2)), t3))
            right_assoc = SemConnective(c1.lower(), (t1, SemConnective(c2.lower(), (t2, t3))))
            return CompositionalSemanticsReport(
                ambiguous=True,
                readings=[
                    QuantifierReading("R1_left_assoc", f"(({p1}) {c1} ({p2})) {c2} ({p3})", left_assoc),
                    QuantifierReading("R2_right_assoc", f"({p1}) {c1} (({p2}) {c2} ({p3}))", right_assoc),
                ],
                reason=f"Unparenthesized mixed connectives `{c1}` and `{c2}` have two distinct readings.",
            )

    return CompositionalSemanticsReport(ambiguous=False, readings=[], reason="Unambiguous quantifier/connective structure.")
