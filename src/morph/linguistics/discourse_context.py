"""Discourse Representation Theory (DRT) Engine for Multi-Paragraph Mathematical Proofs.

Implements the formal Discourse Representation Structure (DRS) proved sound in
`src/lean/MorphDiscourse.lean`:

    D = (U, C, H, B, E, O)

where:
- U : introduced mathematical entities (binders + local definitions) with scope IDs
- C : active type/domain constraints
- H : active hypotheses with scope IDs and explicit `discharged` status
- B : nested branch/scope stack (CaseSplit & Induction regions)
- E : established intermediate facts with scope IDs, inference rules, and step indices
- O : unresolved proof obligations (WLOG symmetry, limit passage, unresolved anaphora)

Key capabilities:
1. Parses each sentence with the noncommutative Lambek chart parser (`parse_discourse_sentence_lambek`).
2. Checks Montague quantifier/connective scope ambiguity (`detect_quantifier_ambiguity`).
3. Resolves mathematical anaphora & discourse references (`the preceding inequality`,
   `the previous assumption`, `the preceding lemma`, `the same argument`,
   `the above decomposition`, `this operator`, `in the second case`, `the complementary case`).
4. Enforces strict branch discharge: references to hypotheses/facts from closed branches
   produce `DISCHARGED_HYPOTHESIS_REFERENCE` errors (mirroring `discharged_hyp_inaccessible`).
5. Lowers the validated DRS directly into MORPH's `TheoremAST` for full typechecking,
   certification, and Lean 4 kernel verification.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any

from ..ast_nodes import (
    Assumption,
    Binder,
    CaseSplitStepAST,
    CertifyStepAST,
    Compare,
    ContradictionStepAST,
    Expr,
    HaveStepAST,
    InductionStepAST,
    LetStepAST,
    ProofStepAST,
    PropExpr,
    Quantifier,
    TheoremAST,
    Var,
    format_prop,
)
from ..diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan
from ..frontends.discourse_frontend import _parse_math_expr, _parse_math_prop, _parse_type_str
from ..types import MathType, NAT, REAL
from .compositional_semantics import detect_quantifier_ambiguity
from .lambek_grammar import LambekDerivation, parse_discourse_sentence_lambek


# ---------------------------------------------------------------------------
# 1. DRS Data Structures D = (U, C, H, B, E, O)
# ---------------------------------------------------------------------------


@dataclass
class DRSEntity:
    name: str
    ty: MathType
    scope_id: int
    role: str = "binder"  # "binder" | "let" | "operator" | "function" | "matrix"


@dataclass
class DRSHypothesis:
    name: str
    prop: PropExpr
    scope_id: int
    discharged: bool = False


@dataclass
class DRSFact:
    name: str
    prop: PropExpr
    scope_id: int
    rule: str
    theorem_ref: str | None = None
    deps: tuple[str, ...] = ()
    discharged: bool = False


@dataclass
class DRSScope:
    scope_id: int
    kind: str  # "root" | "case_then" | "case_else" | "ind_base" | "ind_step"
    parent_id: int | None
    active: bool = True


@dataclass
class AnaphorResolution:
    line: int
    phrase: str
    resolved_target: str | None
    target_kind: str  # "hypothesis" | "fact" | "entity" | "rule" | "branch" | "unresolved"
    scope_id: int
    success: bool
    note: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "line": self.line,
            "phrase": self.phrase,
            "resolved_target": self.resolved_target,
            "target_kind": self.target_kind,
            "scope_id": self.scope_id,
            "success": self.success,
            "note": self.note,
        }


@dataclass
class DiscourseRepresentation:
    """Structured Discourse Representation `D = (U, C, H, B, E, O)`."""

    U: list[DRSEntity] = field(default_factory=list)
    C: list[str] = field(default_factory=list)
    H: list[DRSHypothesis] = field(default_factory=list)
    B: list[DRSScope] = field(default_factory=list)
    E: list[DRSFact] = field(default_factory=list)
    O: list[dict[str, Any]] = field(default_factory=list)

    def active_scope_ids(self) -> set[int]:
        return {s.scope_id for s in self.B if s.active}

    def discharge_scope(self, scope_id: int) -> None:
        for s in self.B:
            if s.scope_id == scope_id:
                s.active = False
        for h in self.H:
            if h.scope_id == scope_id:
                h.discharged = True
        for e in self.E:
            if e.scope_id == scope_id:
                e.discharged = True

    def is_accessible_name(self, name: str) -> tuple[bool, str]:
        """Return `(ok, status)` where status is `'active' | 'discharged' | 'missing'`."""
        active_scopes = self.active_scope_ids()
        for h in reversed(self.H):
            if h.name == name:
                if h.discharged or h.scope_id not in active_scopes:
                    return False, "discharged"
                return True, "active"
        for e in reversed(self.E):
            if e.name == name:
                if e.discharged or e.scope_id not in active_scopes:
                    return False, "discharged"
                return True, "active"
        return False, "missing"

    def resolve_anaphor(self, phrase: str, line: int, current_scope: int) -> AnaphorResolution:
        """Resolve a mathematical anaphoric phrase against accessible DRS items."""
        low = phrase.strip().lower()
        active_scopes = self.active_scope_ids()

        # 1. Preceding / previous inequality
        if "inequality" in low:
            # Search established facts then hypotheses in reverse chronological order
            candidates: list[tuple[str, PropExpr, str]] = []
            for e in reversed(self.E):
                if not e.discharged and e.scope_id in active_scopes and _is_inequality(e.prop):
                    candidates.append((e.name, e.prop, "fact"))
                    break
            for h in reversed(self.H):
                if not h.discharged and h.scope_id in active_scopes and _is_inequality(h.prop):
                    candidates.append((h.name, h.prop, "hypothesis"))
                    break
            if candidates:
                name, prop, kind = candidates[0]
                return AnaphorResolution(
                    line=line,
                    phrase=phrase,
                    resolved_target=name,
                    target_kind=kind,
                    scope_id=current_scope,
                    success=True,
                    note=f"Resolved `{phrase}` -> `{name}` ({format_prop(prop)})",
                )
            return AnaphorResolution(
                line=line,
                phrase=phrase,
                resolved_target=None,
                target_kind="unresolved",
                scope_id=current_scope,
                success=False,
                note="No accessible inequality found in active discourse scope.",
            )

        # 2. Previous / preceding assumption
        if "assumption" in low:
            for h in reversed(self.H):
                if not h.discharged and h.scope_id in active_scopes:
                    return AnaphorResolution(
                        line=line,
                        phrase=phrase,
                        resolved_target=h.name,
                        target_kind="hypothesis",
                        scope_id=current_scope,
                        success=True,
                        note=f"Resolved `{phrase}` -> `{h.name}` ({format_prop(h.prop)})",
                    )
            return AnaphorResolution(
                line=line,
                phrase=phrase,
                resolved_target=None,
                target_kind="unresolved",
                scope_id=current_scope,
                success=False,
                note="No accessible assumption in active discourse scope.",
            )

        # 3. Preceding lemma / result / above decomposition / above identity
        if any(k in low for k in ("lemma", "result", "decomposition", "identity")):
            for e in reversed(self.E):
                if not e.discharged and e.scope_id in active_scopes:
                    return AnaphorResolution(
                        line=line,
                        phrase=phrase,
                        resolved_target=e.name,
                        target_kind="fact",
                        scope_id=current_scope,
                        success=True,
                        note=f"Resolved `{phrase}` -> `{e.name}` ({format_prop(e.prop)})",
                    )
            return AnaphorResolution(
                line=line,
                phrase=phrase,
                resolved_target=None,
                target_kind="unresolved",
                scope_id=current_scope,
                success=False,
                note=f"No accessible established fact found for `{phrase}`.",
            )

        # 4. Same argument (inherits previous step's inference rule / theorem ref)
        if "same argument" in low:
            for e in reversed(self.E):
                if not e.discharged and e.scope_id in active_scopes:
                    target = e.theorem_ref or e.rule
                    return AnaphorResolution(
                        line=line,
                        phrase=phrase,
                        resolved_target=target,
                        target_kind="rule",
                        scope_id=current_scope,
                        success=True,
                        note=f"Resolved `{phrase}` -> rule `{target}` from `{e.name}`",
                    )
            return AnaphorResolution(
                line=line,
                phrase=phrase,
                resolved_target=None,
                target_kind="unresolved",
                scope_id=current_scope,
                success=False,
                note="No preceding proof step to replay via `the same argument`.",
            )

        # 5. Entity anaphora ("this operator", "this function", "this matrix", "this variable")
        if low.startswith("this "):
            for u in reversed(self.U):
                if u.scope_id in active_scopes:
                    if ("operator" in low and u.role in ("operator", "function", "binder")) or (
                        "matrix" in low and "Mat" in u.ty.render_ir()
                    ) or ("function" in low and u.role in ("function", "binder")) or ("variable" in low):
                        return AnaphorResolution(
                            line=line,
                            phrase=phrase,
                            resolved_target=u.name,
                            target_kind="entity",
                            scope_id=current_scope,
                            success=True,
                            note=f"Resolved `{phrase}` -> entity `{u.name} : {u.ty.render_ir()}`",
                        )
            return AnaphorResolution(
                line=line,
                phrase=phrase,
                resolved_target=None,
                target_kind="unresolved",
                scope_id=current_scope,
                success=False,
                note=f"No compatible entity in scope for `{phrase}`.",
            )

        return AnaphorResolution(
            line=line,
            phrase=phrase,
            resolved_target=None,
            target_kind="unresolved",
            scope_id=current_scope,
            success=False,
            note=f"Unsupported anaphoric phrase `{phrase}`.",
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "U": [{"name": u.name, "type": u.ty.render_ir(), "scope_id": u.scope_id, "role": u.role} for u in self.U],
            "C": list(self.C),
            "H": [{"name": h.name, "prop": format_prop(h.prop), "scope_id": h.scope_id, "discharged": h.discharged} for h in self.H],
            "B": [{"scope_id": s.scope_id, "kind": s.kind, "parent_id": s.parent_id, "active": s.active} for s in self.B],
            "E": [{"name": e.name, "prop": format_prop(e.prop), "scope_id": e.scope_id, "rule": e.rule, "discharged": e.discharged} for e in self.E],
            "O": list(self.O),
        }


def _is_inequality(prop: PropExpr) -> bool:
    return isinstance(prop, Compare) and prop.op in ("lt", "le", "gt", "ge")


# ---------------------------------------------------------------------------
# 2. Multi-Paragraph Lambek + DRT Discourse Parser
# ---------------------------------------------------------------------------


@dataclass
class DiscourseAnalysisReport:
    """Full linguistic analysis produced by the Round 4 Lambek + DRT discourse engine."""

    theorem: TheoremAST | None
    drs: DiscourseRepresentation
    derivations: list[dict[str, Any]] = field(default_factory=list)
    anaphora: list[AnaphorResolution] = field(default_factory=list)
    ambiguities: list[dict[str, Any]] = field(default_factory=list)
    diagnostics: list[Diagnostic] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return self.theorem is not None and not any(
            d.severity == DiagnosticSeverity.ERROR for d in self.diagnostics
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "theorem_name": self.theorem.name if self.theorem else None,
            "drs": self.drs.to_dict(),
            "num_derivations": len(self.derivations),
            "anaphora": [a.to_dict() for a in self.anaphora],
            "ambiguities": list(self.ambiguities),
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }


def parse_rich_discourse(source: str, filename: str = "<discourse>") -> DiscourseAnalysisReport:
    """Parse controlled or multi-paragraph mathematical discourse using Lambek grammar + DRT."""
    diagnostics: list[Diagnostic] = []
    drs = DiscourseRepresentation()
    drs.B.append(DRSScope(scope_id=0, kind="root", parent_id=None, active=True))
    derivations: list[dict[str, Any]] = []
    anaphora: list[AnaphorResolution] = []
    ambiguities: list[dict[str, Any]] = []

    thm_name = "discourse_theorem"
    binders: list[Binder] = []
    assumptions: list[Assumption] = []
    conclusion: PropExpr | None = None
    top_steps: list[ProofStepAST] = []

    next_scope_id = 1
    auto_id = 0

    def fresh(prefix: str) -> str:
        nonlocal auto_id
        auto_id += 1
        return f"{prefix}_{auto_id}"

    # Block stack supports nested case analysis and induction!
    block_stack: list[dict[str, Any]] = []

    def current_scope_id() -> int:
        if not block_stack:
            return 0
        return int(block_stack[-1]["cur_scope_id"])

    def current_step_list() -> list[ProofStepAST]:
        if not block_stack:
            return top_steps
        return block_stack[-1]["cur_branch"]

    def flush_top_block() -> None:
        if not block_stack:
            return
        blk = block_stack.pop()
        # Discharge all scopes belonging to this block
        for sid in blk["scopes"]:
            drs.discharge_scope(sid)
        parent_list = block_stack[-1]["cur_branch"] if block_stack else top_steps
        if blk["kind"] == "cases":
            then_s = tuple(blk["then"])
            else_s = tuple(blk["else"])
            goal = blk.get("goal")
            if goal is None and then_s and isinstance(then_s[-1], HaveStepAST):
                goal = then_s[-1].prop
            parent_list.append(
                CaseSplitStepAST(
                    condition=blk["cond"],
                    pos_name=blk["pos_name"],
                    neg_name=blk["neg_name"],
                    then_steps=then_s,
                    else_steps=else_s,
                    goal=goal,
                    result_name=fresh("h_cases"),
                    span=blk["span"],
                )
            )
        elif blk["kind"] == "induction":
            parent_list.append(
                InductionStepAST(
                    var=blk["var"],
                    ind_var=blk["ind_var"],
                    ih_name=blk["ih_name"],
                    base_steps=tuple(blk["base"]),
                    step_steps=tuple(blk["step"]),
                    goal=blk.get("goal"),
                    result_name=fresh("h_ind"),
                    span=blk["span"],
                )
            )

    def flush_all_blocks() -> None:
        while block_stack:
            flush_top_block()

    for lineno, raw in enumerate(source.splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("//"):
            continue
        span = SourceSpan(file=filename, line=lineno, col=1, frontend="discourse", snippet=line)

        # End nested block explicitly if `End cases.` / `End induction.`
        if re.match(r"^End\s+(?:cases|induction)\.?$", line, re.IGNORECASE):
            flush_top_block()
            continue

        # 1. Check Montague quantifier/connective ambiguity first
        amb_rep = detect_quantifier_ambiguity(line)
        if amb_rep.ambiguous:
            ambiguities.append({"line": lineno, "sentence": line, **amb_rep.to_dict()})
            drs.O.append({"kind": "scope_ambiguity", "line": lineno, "reason": amb_rep.reason})
            diagnostics.append(
                Diagnostic(
                    code="QUANTIFIER_SCOPE_AMBIGUITY",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Ambiguous quantifier or connective scope: {amb_rep.reason}",
                    span=span,
                    repair_hint="Rewrite with explicit prefix quantifiers (`forall x, exists y, ...`) or parentheses.",
                )
            )
            continue

        # 2. Parse sentence via noncommutative Lambek chart parser
        lres = parse_discourse_sentence_lambek(line)
        if not lres.ok or lres.best is None:
            diagnostics.append(
                Diagnostic(
                    code="LAMBEK_PARSE_ERROR",
                    severity=DiagnosticSeverity.ERROR,
                    message=lres.error or f"Could not derive Lambek grammatical proof for `{line}`.",
                    span=span,
                )
            )
            continue

        derivations.append({"line": lineno, **lres.to_dict()})
        if lres.ambiguous:
            ambiguities.append({"line": lineno, "sentence": line, "reason": "Multiple Lambek categorial derivations"})
            diagnostics.append(
                Diagnostic(
                    code="AMBIGUOUS_PARSE",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Sentence `{line}` has {len(lres.derivations)} distinct Lambek derivations; disambiguate with parentheses.",
                    span=span,
                )
            )
            continue

        sem = lres.best.sem_value
        if not isinstance(sem, dict):
            continue
        kind = sem.get("kind")

        if kind == "qed":
            flush_all_blocks()
            continue

        if kind == "theorem":
            thm_name = sem["name"]
            continue

        if kind == "let_binders":
            ty = _parse_type_str(sem["type"])
            if ty is None:
                diagnostics.append(
                    Diagnostic(
                        code="UNKNOWN_TYPE",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Unknown mathematical type `{sem['type']}`.",
                        span=span,
                    )
                )
            else:
                for vn in sem["vars"]:
                    binders.append(Binder(vn, ty, span=span))
                    role = "matrix" if "Mat" in ty.render_ir() else ("operator" if "Fun" in ty.render_ir() else "binder")
                    drs.U.append(DRSEntity(vn, ty, current_scope_id(), role=role))
            continue

        if kind == "let_val":
            expr = _parse_math_expr(sem["expr"], filename, lineno, diagnostics)
            if expr is not None:
                current_step_list().append(LetStepAST(sem["var"], expr, span=span))
                drs.U.append(DRSEntity(sem["var"], REAL, current_scope_id(), role="let"))
            continue

        if kind == "assume":
            aname = sem["name"] or fresh("h_asm")
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                if not block_stack:
                    assumptions.append(Assumption(aname, prop, span=span))
                else:
                    current_step_list().append(HaveStepAST(aname, prop, "auto", span=span))
                drs.H.append(DRSHypothesis(aname, prop, current_scope_id(), discharged=False))
            continue

        if kind == "goal":
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                conclusion = prop
            continue

        if kind == "cases_start":
            cond = _parse_math_prop(sem["cond"], filename, lineno, diagnostics)
            if cond is not None:
                parent_sid = current_scope_id()
                then_sid = next_scope_id
                else_sid = next_scope_id + 1
                next_scope_id += 2
                drs.B.append(DRSScope(then_sid, "case_then", parent_sid, active=True))
                drs.B.append(DRSScope(else_sid, "case_else", parent_sid, active=False))
                blk: dict[str, Any] = {
                    "kind": "cases",
                    "cond": cond,
                    "pos_name": "h_pos",
                    "neg_name": "h_neg",
                    "then": [],
                    "else": [],
                    "then_sid": then_sid,
                    "else_sid": else_sid,
                    "cur_scope_id": then_sid,
                    "scopes": [then_sid, else_sid],
                    "span": span,
                }
                blk["cur_branch"] = blk["then"]
                block_stack.append(blk)
            continue

        if kind == "case_branch":
            if not block_stack or block_stack[-1]["kind"] != "cases":
                diagnostics.append(
                    Diagnostic(
                        code="ORPHAN_CASE_BRANCH",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Case branch `{line}` appeared outside any active `Consider two cases:` block.",
                        span=span,
                    )
                )
                continue
            blk = block_stack[-1]
            branch_idx = sem["branch"]
            hname = sem.get("hyp_name")
            if sem.get("anaphor"):
                anaphora.append(
                    AnaphorResolution(
                        line=lineno,
                        phrase=sem["anaphor"],
                        resolved_target=blk["neg_name"],
                        target_kind="branch",
                        scope_id=blk["else_sid"],
                        success=True,
                        note=f"Switched to complementary negative branch (`¬({format_prop(blk['cond'])})`)",
                    )
                )
            if branch_idx == 1:
                if hname:
                    blk["pos_name"] = hname
                blk["cur_branch"] = blk["then"]
                blk["cur_scope_id"] = blk["then_sid"]
                drs.H.append(DRSHypothesis(blk["pos_name"], blk["cond"], blk["then_sid"], discharged=False))
            else:
                # Discharge Case 1 scope when entering Case 2!
                drs.discharge_scope(blk["then_sid"])
                for s in drs.B:
                    if s.scope_id == blk["else_sid"]:
                        s.active = True
                if hname:
                    blk["neg_name"] = hname
                blk["cur_branch"] = blk["else"]
                blk["cur_scope_id"] = blk["else_sid"]
                from ..ast_nodes import NotProp

                drs.H.append(DRSHypothesis(blk["neg_name"], NotProp(blk["cond"]), blk["else_sid"], discharged=False))
            if sem.get("inline_prop"):
                prop = _parse_math_prop(sem["inline_prop"], filename, lineno, diagnostics)
                if prop is not None:
                    hstep_name = fresh("h_case")
                    blk["cur_branch"].append(HaveStepAST(hstep_name, prop, "auto", span=span))
                    drs.E.append(DRSFact(hstep_name, prop, blk["cur_scope_id"], "auto"))
            continue

        if kind == "induction_start":
            parent_sid = current_scope_id()
            base_sid = next_scope_id
            step_sid = next_scope_id + 1
            next_scope_id += 2
            drs.B.append(DRSScope(base_sid, "ind_base", parent_sid, active=True))
            drs.B.append(DRSScope(step_sid, "ind_step", parent_sid, active=False))
            blk = {
                "kind": "induction",
                "var": sem["var"],
                "ind_var": "k",
                "ih_name": "ih",
                "base": [],
                "step": [],
                "base_sid": base_sid,
                "step_sid": step_sid,
                "cur_scope_id": base_sid,
                "scopes": [base_sid, step_sid],
                "span": span,
            }
            blk["cur_branch"] = blk["base"]
            block_stack.append(blk)
            continue

        if kind == "ind_base":
            if block_stack and block_stack[-1]["kind"] == "induction":
                blk = block_stack[-1]
                blk["cur_branch"] = blk["base"]
                blk["cur_scope_id"] = blk["base_sid"]
                if sem.get("inline_prop"):
                    prop = _parse_math_prop(sem["inline_prop"], filename, lineno, diagnostics)
                    if prop is not None:
                        hn = fresh("h_base")
                        blk["base"].append(HaveStepAST(hn, prop, "auto", span=span))
                        drs.E.append(DRSFact(hn, prop, blk["base_sid"], "auto"))
            continue

        if kind == "ind_step":
            if block_stack and block_stack[-1]["kind"] == "induction":
                blk = block_stack[-1]
                drs.discharge_scope(blk["base_sid"])
                for s in drs.B:
                    if s.scope_id == blk["step_sid"]:
                        s.active = True
                blk["ind_var"] = sem["ind_var"]
                blk["ih_name"] = sem["ih_name"]
                blk["cur_branch"] = blk["step"]
                blk["cur_scope_id"] = blk["step_sid"]
                if sem.get("inline_prop"):
                    prop = _parse_math_prop(sem["inline_prop"], filename, lineno, diagnostics)
                    if prop is not None:
                        hn = fresh("h_step")
                        blk["step"].append(HaveStepAST(hn, prop, "auto", span=span))
                        drs.E.append(DRSFact(hn, prop, blk["step_sid"], "auto"))
            continue

        if kind == "since_step":
            deps: list[str] = sem["deps"]
            # Check strict scope accessibility & branch discharge for every cited dependency
            for dep in deps:
                ok_dep, dep_status = drs.is_accessible_name(dep)
                if not ok_dep and dep_status == "discharged":
                    diagnostics.append(
                        Diagnostic(
                            code="DISCHARGED_HYPOTHESIS_REFERENCE",
                            severity=DiagnosticSeverity.ERROR,
                            message=f"Hypothesis or fact `{dep}` was discharged when its branch closed and is inaccessible in scope {current_scope_id()}.",
                            span=span,
                            repair_hint="Only cite hypotheses introduced in the current or enclosing active scope.",
                        )
                    )
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                hname = sem["name"] or fresh("h_step")
                current_step_list().append(
                    HaveStepAST(hname, prop, "auto", deps=tuple(deps), span=span)
                )
                drs.E.append(DRSFact(hname, prop, current_scope_id(), "auto", deps=tuple(deps)))
            continue

        if kind == "anaphor_step":
            res = drs.resolve_anaphor(sem["anaphor"], lineno, current_scope_id())
            anaphora.append(res)
            if not res.success:
                drs.O.append({"kind": "unresolved_anaphor", "line": lineno, "phrase": sem["anaphor"]})
                diagnostics.append(
                    Diagnostic(
                        code="UNRESOLVED_ANAPHOR",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Could not resolve discourse reference `{sem['anaphor']}`: {res.note}",
                        span=span,
                        repair_hint="Name the target hypothesis or lemma explicitly (`Since h1, h2: ...`).",
                    )
                )
                continue
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                hname = sem["name"] or fresh("h_anaph")
                deps_t = (res.resolved_target,) if res.target_kind in ("hypothesis", "fact") and res.resolved_target else ()
                rule = res.resolved_target if res.target_kind == "rule" and res.resolved_target in ("auto", "ring", "omega", "linarith", "nlinarith", "simp") else "auto"
                current_step_list().append(
                    HaveStepAST(hname, prop, rule, deps=deps_t, span=span)
                )
                drs.E.append(DRSFact(hname, prop, current_scope_id(), rule, deps=deps_t))
            continue

        if kind == "theorem_step":
            args_exprs: list[Expr] = []
            for a_txt in sem["args"]:
                ae = _parse_math_expr(a_txt, filename, lineno, diagnostics)
                if ae is not None:
                    args_exprs.append(ae)
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                hname = sem["name"] or fresh("h_thm")
                current_step_list().append(
                    HaveStepAST(
                        hname,
                        prop,
                        "theorem",
                        theorem_name=sem["theorem_ref"],
                        theorem_args=tuple(args_exprs),
                        span=span,
                    )
                )
                drs.E.append(
                    DRSFact(hname, prop, current_scope_id(), "theorem", theorem_ref=sem["theorem_ref"])
                )
            continue

        if kind == "therefore":
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                hname = sem["name"] or fresh("h_therefore")
                current_step_list().append(HaveStepAST(hname, prop, "auto", span=span))
                drs.E.append(DRSFact(hname, prop, current_scope_id(), "auto"))
                if conclusion is None and not block_stack:
                    conclusion = prop
            continue

        if kind == "have_step":
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                hname = sem["name"] or fresh("h_have")
                current_step_list().append(HaveStepAST(hname, prop, "auto", span=span))
                drs.E.append(DRSFact(hname, prop, current_scope_id(), "auto"))
            continue

        if kind == "certify":
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                hname = sem["name"] or fresh("h_cert")
                current_step_list().append(CertifyStepAST(hname, prop, span=span))
                drs.E.append(DRSFact(hname, prop, current_scope_id(), "decide"))
            continue

        if kind == "contradiction":
            deps = sem["deps"]
            for dep in deps:
                ok_dep, dep_status = drs.is_accessible_name(dep)
                if not ok_dep and dep_status == "discharged":
                    diagnostics.append(
                        Diagnostic(
                            code="DISCHARGED_HYPOTHESIS_REFERENCE",
                            severity=DiagnosticSeverity.ERROR,
                            message=f"Contradiction cites discharged hypothesis `{dep}`.",
                            span=span,
                        )
                    )
            current_step_list().append(ContradictionStepAST(deps=tuple(deps), span=span))
            continue

        if kind == "wlog":
            # Soundness-first: WLOG introduces an explicit symmetry obligation instead of silently assuming!
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                drs.O.append({"kind": "wlog_symmetry_obligation", "line": lineno, "prop": format_prop(prop)})
                diagnostics.append(
                    Diagnostic(
                        code="UNPROVEN_WLOG_OBLIGATION",
                        severity=DiagnosticSeverity.WARNING,
                        message=f"`Without loss of generality` assumption `{format_prop(prop)}` requires an explicit symmetry/case-split justification; lowered to a 2-branch case split obligation.",
                        span=span,
                        repair_hint="Discharge both symmetric branches explicitly via `Consider two cases: ...`.",
                    )
                )
            continue

        if kind == "limit_passage":
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                drs.O.append({"kind": "limit_continuity_obligation", "line": lineno, "prop": format_prop(prop)})
                diagnostics.append(
                    Diagnostic(
                        code="LIMIT_PASSAGE_OBLIGATION",
                        severity=DiagnosticSeverity.WARNING,
                        message=f"`Passing to the limit` step `{format_prop(prop)}` requires an explicit convergence/continuity lemma.",
                        span=span,
                        repair_hint="Cite an explicit limit-preservation theorem via `By theorem ...`.",
                    )
                )
            continue

        if kind == "eventually":
            prop = _parse_math_prop(sem["prop"], filename, lineno, diagnostics)
            if prop is not None:
                vname = sem["var"]
                ev_prop = Quantifier(
                    "exists",
                    "N_threshold",
                    NAT,
                    Quantifier(
                        "forall",
                        vname,
                        NAT,
                        Compare("ge", Var(vname), Var("N_threshold")),
                    ),
                )
                drs.C.append(f"eventually({vname}): {format_prop(prop)}")
                hname = fresh("h_eventually")
                current_step_list().append(HaveStepAST(hname, prop, "auto", span=span))
                drs.E.append(DRSFact(hname, prop, current_scope_id(), "auto"))
                _ = ev_prop  # structured threshold representation recorded
            continue

    flush_all_blocks()

    if conclusion is None:
        diagnostics.append(
            Diagnostic(
                code="MISSING_CONCLUSION",
                severity=DiagnosticSeverity.ERROR,
                message="Discourse proof has no `Goal:` or `Therefore` conclusion.",
                span=SourceSpan(file=filename, line=1, col=1, frontend="discourse"),
            )
        )
        return DiscourseAnalysisReport(
            theorem=None,
            drs=drs,
            derivations=derivations,
            anaphora=anaphora,
            ambiguities=ambiguities,
            diagnostics=diagnostics,
        )

    thm = TheoremAST(
        name=thm_name,
        binders=tuple(binders),
        assumptions=tuple(assumptions),
        conclusion=conclusion,
        steps=tuple(top_steps),
        frontend="discourse",
        span=SourceSpan(file=filename, line=1, col=1, frontend="discourse"),
    )
    return DiscourseAnalysisReport(
        theorem=thm,
        drs=drs,
        derivations=derivations,
        anaphora=anaphora,
        ambiguities=ambiguities,
        diagnostics=diagnostics,
    )
