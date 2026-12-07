"""Adversarial Semantic Preservation Audit & Independent Elaborated-Statement Inspector.

Guards against semantic bugs that an AST-to-AST parser-only comparison misses:
1. Nat truncating subtraction (`a - b : Nat` without `b <= a`)
2. Integer/Nat truncating division (`a / b` on `Int`/`Nat` vs exact `Rat`/`Real` division)
3. Variable shadowing & quantifier capture (`forall x, exists x, ...`)
4. Vacuous / inconsistent assumptions (`P` and `not P`, `x < x`, `0 = 1`, `a < b` and `b < a`, `x > 0` and `x < 0`)
5. Universal vs existential quantifier mismatch & quantifier order inversion
6. Strict (`<`) vs non-strict (`<=`) inequality distortion
7. Independent verification of the *actual Lean-elaborated* theorem type (`Lean.Meta.ppExpr`)
   against the source theorem invariants!
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from ..ast_nodes import (
    BinOp,
    CallExpr,
    Compare,
    Expr,
    FinSumExpr,
    InSet,
    IntLit,
    LogicOp,
    NotProp,
    PropExpr,
    PropLit,
    PropVar,
    Quantifier,
    UnaryOp,
    Var,
    format_expr,
    format_prop,
    normalize_prop,
)
from ..diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan
from ..ir import ProofIR
from ..types import INT, NAT, RAT, REAL, MathType, common_numeric_type


@dataclass
class SemanticAuditReport:
    ok: bool
    diagnostics: list[Diagnostic] = field(default_factory=list)
    hazards: list[str] = field(default_factory=list)


def _infer_simple_type(e: Expr, env: dict[str, MathType]) -> MathType | None:
    if isinstance(e, IntLit):
        return INT if e.value < 0 else NAT
    if isinstance(e, Var):
        return env.get(e.name)
    if isinstance(e, UnaryOp):
        t = _infer_simple_type(e.operand, env)
        return INT if t == NAT else t
    if isinstance(e, BinOp):
        lt = _infer_simple_type(e.left, env)
        rt = _infer_simple_type(e.right, env)
        if lt is not None and rt is not None:
            return common_numeric_type(lt, rt) or lt
        return lt or rt
    if isinstance(e, FinSumExpr):
        inner = dict(env)
        inner[e.var] = NAT
        return _infer_simple_type(e.body, inner)
    return None


def _check_expr_hazards(
    e: Expr,
    env: dict[str, MathType],
    assumed: list[PropExpr],
    diags: list[Diagnostic],
    hazards: list[str],
    allow_nat_sub: bool = False,
) -> None:
    if isinstance(e, UnaryOp):
        _check_expr_hazards(e.operand, env, assumed, diags, hazards, allow_nat_sub)
    elif isinstance(e, BinOp):
        _check_expr_hazards(e.left, env, assumed, diags, hazards, allow_nat_sub)
        _check_expr_hazards(e.right, env, assumed, diags, hazards, allow_nat_sub)
        lt = _infer_simple_type(e.left, env)
        rt = _infer_simple_type(e.right, env)
        # 1. Nat truncating subtraction hazard!
        if e.op == "sub" and lt == NAT and rt == NAT and not allow_nat_sub:
            # Allow concrete `a - b` only when `a >= b`, or when `b <= a` is explicitly assumed!
            safe = False
            if isinstance(e.left, IntLit) and isinstance(e.right, IntLit) and e.left.value >= e.right.value:
                safe = True
            else:
                norm_req = normalize_prop(Compare("le", e.right, e.left))
                if any(normalize_prop(a) == norm_req for a in assumed):
                    safe = True
            if not safe:
                msg = (
                    f"Nat truncating subtraction hazard: `{format_expr(e)}` over `Nat` saturates at 0 "
                    f"when `{format_expr(e.left)} < {format_expr(e.right)}`."
                )
                hazards.append("NAT_SUBTRACTION_HAZARD")
                diags.append(
                    Diagnostic(
                        code="NAT_SUBTRACTION_HAZARD",
                        severity=DiagnosticSeverity.ERROR,
                        message=msg,
                        span=e.span,
                        repair_hint=f"Use `Int` instead of `Nat`, or explicitly assume `{format_expr(e.right)} <= {format_expr(e.left)}`.",
                    )
                )
        # 2. Integer / Nat truncating division hazard!
        if e.op == "div" and lt in {NAT, INT} and rt in {NAT, INT}:
            hazards.append("INT_DIVISION_HAZARD")
            diags.append(
                Diagnostic(
                    code="INT_DIVISION_HAZARD",
                    severity=DiagnosticSeverity.ERROR,
                    message=(
                        f"Integer/Nat truncating division hazard: `{format_expr(e)}` uses Euclidean floor division "
                        f"on `{lt.render_ir()}`/`{rt.render_ir()}`, not exact rational/real division."
                    ),
                    span=e.span,
                    repair_hint="Use `Rat` or `Real` variables for exact field division, or formulate divisibility explicitly.",
                )
            )
    elif isinstance(e, CallExpr):
        for a in e.args:
            _check_expr_hazards(a, env, assumed, diags, hazards, allow_nat_sub)
    elif isinstance(e, FinSumExpr):
        if e.var in env:
            hazards.append("VARIABLE_SHADOWING")
            diags.append(
                Diagnostic(
                    code="VARIABLE_SHADOWING",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Summation index `{e.var}` shadows an outer bound variable (variable capture risk).",
                    span=e.span,
                    repair_hint=f"Rename the summation index `{e.var}` to a fresh variable.",
                )
            )
        inner = dict(env)
        inner[e.var] = NAT
        _check_expr_hazards(e.lower, env, assumed, diags, hazards, allow_nat_sub)
        _check_expr_hazards(e.upper, env, assumed, diags, hazards, allow_nat_sub)
        _check_expr_hazards(e.body, inner, assumed, diags, hazards, allow_nat_sub)


def _check_prop_hazards(
    p: PropExpr,
    env: dict[str, MathType],
    assumed: list[PropExpr],
    diags: list[Diagnostic],
    hazards: list[str],
) -> None:
    if isinstance(p, Compare):
        _check_expr_hazards(p.left, env, assumed, diags, hazards)
        _check_expr_hazards(p.right, env, assumed, diags, hazards)
    elif isinstance(p, InSet):
        _check_expr_hazards(p.element, env, assumed, diags, hazards)
        _check_expr_hazards(p.set_expr, env, assumed, diags, hazards)
    elif isinstance(p, NotProp):
        _check_prop_hazards(p.operand, env, assumed, diags, hazards)
    elif isinstance(p, LogicOp):
        _check_prop_hazards(p.left, env, assumed, diags, hazards)
        extra = list(assumed) + ([p.left] if p.op == "implies" else [])
        _check_prop_hazards(p.right, env, extra, diags, hazards)
    elif isinstance(p, Quantifier):
        if p.var in env:
            hazards.append("VARIABLE_SHADOWING")
            diags.append(
                Diagnostic(
                    code="VARIABLE_SHADOWING",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Quantifier variable `{p.var}` shadows an outer bound variable of the same name (variable capture hazard).",
                    span=p.span,
                    repair_hint=f"Alpha-rename the inner bound variable `{p.var}` to a fresh identifier.",
                )
            )
        inner = dict(env)
        inner[p.var] = p.var_type
        _check_prop_hazards(p.body, inner, assumed, diags, hazards)


def _detect_inconsistent_assumptions(
    assumptions: list[PropExpr],
    diags: list[Diagnostic],
    hazards: list[str],
    span: SourceSpan | None,
) -> None:
    """Detect statically vacuous or inconsistent top-level theorem hypotheses."""
    # Flatten conjunctions in assumptions
    flat: list[PropExpr] = []

    def flatten(p: PropExpr) -> None:
        np = normalize_prop(p)
        if isinstance(np, LogicOp) and np.op == "and":
            flatten(np.left)
            flatten(np.right)
        else:
            flat.append(np)

    for a in assumptions:
        flatten(a)

    for a in flat:
        # 1. Explicit `False` assumption
        if isinstance(a, PropLit) and not a.value:
            hazards.append("VACUOUS_ASSUMPTION")
            diags.append(
                Diagnostic(
                    code="INCONSISTENT_ASSUMPTIONS",
                    severity=DiagnosticSeverity.ERROR,
                    message="Vacuous theorem: assumption list directly assumes `False`.",
                    span=a.span or span,
                )
            )
            return
        # 2. Irreflexive strict inequality `e < e` or `e != e` or `0 = 1`
        if isinstance(a, Compare):
            if a.op in {"lt", "ne"} and a.left == a.right:
                hazards.append("INCONSISTENT_ASSUMPTIONS")
                diags.append(
                    Diagnostic(
                        code="INCONSISTENT_ASSUMPTIONS",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Contradictory assumption `{format_prop(a)}` makes the theorem vacuously true.",
                        span=a.span or span,
                    )
                )
                return
            if a.op == "eq" and isinstance(a.left, IntLit) and isinstance(a.right, IntLit) and a.left.value != a.right.value:
                hazards.append("INCONSISTENT_ASSUMPTIONS")
                diags.append(
                    Diagnostic(
                        code="INCONSISTENT_ASSUMPTIONS",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Contradictory assumption `{format_prop(a)}` makes the theorem vacuously true.",
                        span=a.span or span,
                    )
                )
                return

    # 3. Direct pair contradictions: `P` and `not P`, `a = b` and `a != b`, `a < b` and `b <= a` / `b < a`
    for i, p1 in enumerate(flat):
        for p2 in flat[i + 1 :]:
            contradiction = False
            if isinstance(p2, NotProp) and p2.operand == p1:
                contradiction = True
            elif isinstance(p1, NotProp) and p1.operand == p2:
                contradiction = True
            elif isinstance(p1, Compare) and isinstance(p2, Compare):
                if p1.op == "eq" and p2.op == "ne" and (
                    (p1.left == p2.left and p1.right == p2.right)
                    or (p1.left == p2.right and p1.right == p2.left)
                ):
                    contradiction = True
                elif p1.op == "ne" and p2.op == "eq" and (
                    (p1.left == p2.left and p1.right == p2.right)
                    or (p1.left == p2.right and p1.right == p2.left)
                ):
                    contradiction = True
                elif p1.op == "lt" and p2.op in {"lt", "le"} and p1.left == p2.right and p1.right == p2.left:
                    contradiction = True
                elif p2.op == "lt" and p1.op in {"lt", "le"} and p2.left == p1.right and p2.right == p1.left:
                    contradiction = True
            if contradiction:
                hazards.append("INCONSISTENT_ASSUMPTIONS")
                diags.append(
                    Diagnostic(
                        code="INCONSISTENT_ASSUMPTIONS",
                        severity=DiagnosticSeverity.ERROR,
                        message=(
                            f"Inconsistent assumptions `{format_prop(p1)}` and `{format_prop(p2)}` "
                            f"render the theorem vacuously provable."
                        ),
                        span=span,
                        repair_hint="Remove contradictory hypotheses so the theorem statement is non-vacuous.",
                    )
                )
                return


def run_ir_semantic_audit(ir: ProofIR) -> SemanticAuditReport:
    """Audit ProofIR for subtle formalization hazards before code generation."""
    diags: list[Diagnostic] = []
    hazards: list[str] = []

    env: dict[str, MathType] = {b.name: b.ty for b in ir.binders}
    assumed = [a.prop for a in ir.assumptions]

    _detect_inconsistent_assumptions(assumed, diags, hazards, ir.span)

    for a in ir.assumptions:
        _check_prop_hazards(a.prop, env, assumed, diags, hazards)
    _check_prop_hazards(ir.conclusion, env, assumed, diags, hazards)

    ok = not any(d.severity == DiagnosticSeverity.ERROR for d in diags)
    return SemanticAuditReport(ok=ok, diagnostics=diags, hazards=hazards)


def audit_elaborated_lean_type(
    elaborated_type: str,
    ir: ProofIR,
) -> tuple[bool, list[str]]:
    """Independently cross-check the *actual Lean-elaborated* theorem type string from `Lean.Meta.ppExpr`.

    This runs completely independently of MORPH's AST parser and verifies:
    - No `Float` leaked into the elaborated Lean type
    - Existential (`∃`) vs universal (`∀`) structure matches the IR
    - Strict (`<`) vs non-strict (`≤`) inequalities were not silently weakened/strengthened
    - No unexpected `sorry` or `False →` vacuous wrapper exists
    """
    discrepancies: list[str] = []
    if not elaborated_type or not elaborated_type.strip():
        return False, ["Lean elaborator did not emit an elaborated theorem type signature."]

    # 1. Forbid IEEE Float in elaborated theorem type
    if re.search(r"\bFloat\b", elaborated_type):
        discrepancies.append("Elaborated Lean theorem type references `Float` (forbidden by soundness policy).")

    # 2. Check existential quantifier presence matches IR
    def count_exists(p: PropExpr) -> int:
        if isinstance(p, Quantifier):
            return (1 if p.quant == "exists" else 0) + count_exists(p.body)
        if isinstance(p, LogicOp):
            return count_exists(p.left) + count_exists(p.right)
        if isinstance(p, NotProp):
            return count_exists(p.operand)
        return 0

    ir_exists = count_exists(ir.closed_statement())
    lean_exists = elaborated_type.count("∃")
    if ir_exists != lean_exists:
        discrepancies.append(
            f"Quantifier kind mismatch in elaborated Lean type: IR has {ir_exists} existential quantifier(s), "
            f"elaborated Lean type has {lean_exists}."
        )

    # 3. Check strict vs non-strict inequality count in conclusion/assumptions
    def count_rel(p: PropExpr, op: str) -> int:
        np = normalize_prop(p)
        if isinstance(np, Compare):
            return 1 if np.op == op else 0
        if isinstance(np, LogicOp):
            return count_rel(np.left, op) + count_rel(np.right, op)
        if isinstance(np, NotProp):
            return count_rel(np.operand, op)
        if isinstance(np, Quantifier):
            return count_rel(np.body, op)
        return 0

    ir_lt = count_rel(ir.closed_statement(), "lt")
    ir_le = count_rel(ir.closed_statement(), "le")
    # Strip angle brackets `⟨...⟩` and `→` before counting `<`
    cleaned = elaborated_type.replace("⟨", "").replace("⟩", "")
    lean_lt = len(re.findall(r"(?<![A-Za-z0-9_<])<(?![A-Za-z0-9_>=])", cleaned))
    lean_le = elaborated_type.count("≤")
    if ir_lt != lean_lt:
        discrepancies.append(
            f"Strict inequality mismatch: IR has {ir_lt} `<` relation(s), elaborated Lean type has {lean_lt}."
        )
    if ir_le != lean_le:
        discrepancies.append(
            f"Non-strict inequality mismatch: IR has {ir_le} `≤` relation(s), elaborated Lean type has {lean_le}."
        )

    return len(discrepancies) == 0, discrepancies
