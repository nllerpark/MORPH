"""Controlled Mathematical Discourse frontend for MORPH.

Maps explicit mathematical discourse markers directly to typed logical operations:
    Theorem <name>:                 -> theorem declaration
    Let <vars> in <Type>.           -> binder introduction
    Assume <h>: <Prop>.             -> hypothesis introduction
    Goal: <Prop>.                   -> theorem conclusion
    Since <h1>, <h2>, <h>: <Prop>.  -> dependency-declared inference step
    By theorem <thm>(<args>), <h>: <Prop>. -> explicit theorem application
    Therefore <Prop>.               -> inference obligation
    Consider two cases: <Cond>.     -> scoped case analysis
      Case 1 (<h_pos>): ...
      Case 2 (<h_neg>): ...
    By induction on <n>:            -> structural induction
      Base case: ...
      Inductive step (<k>, <ih>): ...
    Contradiction from <h1>, <h2>.  -> contradiction elimination
    Certify <h>: <Prop>.            -> exact computational certificate
    QED.                            -> end of proof
"""

from __future__ import annotations

import ast
import re
from dataclasses import dataclass

from ..ast_nodes import (
    Assumption,
    Binder,
    CaseSplitStepAST,
    CertifyStepAST,
    ContradictionStepAST,
    Expr,
    HaveStepAST,
    InductionStepAST,
    ProofStepAST,
    PropExpr,
    TheoremAST,
)
from ..diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan
from ..types import Mat2Type, MathType, SetType, parse_type_name
from .python_frontend import PythonMathParser


@dataclass
class DiscourseParseResult:
    theorem: TheoremAST | None
    diagnostics: list[Diagnostic]


def _normalize_math_syntax(text: str) -> str:
    """Convert common mathematical shorthand (`^`, `<=`, `=>`, `=`) to Python-AST-parseable syntax."""
    s = text.strip().rstrip(".")
    # Replace caret power `^` with `**`
    s = s.replace("^", "**")
    # Replace standalone `=` (not ==, !=, <=, >=, =>) with `==`
    s = re.sub(r"(?<![=!<>])=(?![=>])", "==", s)
    # Replace Unicode symbols if present
    s = s.replace("≤", "<=").replace("≥", ">=").replace("≠", "!=")
    return s


def _parse_math_prop(text: str, filename: str, line: int, diagnostics: list[Diagnostic]) -> PropExpr | None:
    expr_src = _normalize_math_syntax(text)
    helper = PythonMathParser(expr_src, filename=filename)
    try:
        node = ast.parse(expr_src, mode="eval").body
    except SyntaxError as exc:
        diagnostics.append(
            Diagnostic(
                code="DISCOURSE_PROP_SYNTAX",
                severity=DiagnosticSeverity.ERROR,
                message=f"Could not parse proposition `{text}`: {exc.msg}",
                span=SourceSpan(file=filename, line=line, col=1, frontend="discourse", snippet=text),
            )
        )
        return None
    prop = helper._parse_prop(node)
    for d in helper.diagnostics:
        diagnostics.append(
            Diagnostic(
                code=d.code,
                severity=d.severity,
                message=d.message,
                span=SourceSpan(file=filename, line=line, col=1, frontend="discourse", snippet=text),
                repair_hint=d.repair_hint,
            )
        )
    return prop


def _parse_math_expr(text: str, filename: str, line: int, diagnostics: list[Diagnostic]) -> Expr | None:
    expr_src = _normalize_math_syntax(text)
    helper = PythonMathParser(expr_src, filename=filename)
    try:
        node = ast.parse(expr_src, mode="eval").body
    except SyntaxError as exc:
        diagnostics.append(
            Diagnostic(
                code="DISCOURSE_EXPR_SYNTAX",
                severity=DiagnosticSeverity.ERROR,
                message=f"Could not parse expression `{text}`: {exc.msg}",
                span=SourceSpan(file=filename, line=line, col=1, frontend="discourse", snippet=text),
            )
        )
        return None
    expr = helper._parse_expr(node)
    for d in helper.diagnostics:
        diagnostics.append(
            Diagnostic(
                code=d.code,
                severity=d.severity,
                message=d.message,
                span=SourceSpan(file=filename, line=line, col=1, frontend="discourse", snippet=text),
                repair_hint=d.repair_hint,
            )
        )
    return expr


def _parse_type_str(ty_str: str) -> MathType | None:
    s = ty_str.strip().rstrip(".")
    base = parse_type_name(s)
    if base is not None:
        return base
    m = re.match(r"Mat2\[(.+)\]$", s)
    if m:
        inner = _parse_type_str(m.group(1))
        return Mat2Type(inner) if inner else None
    m = re.match(r"Set\[(.+)\]$", s)
    if m:
        inner = _parse_type_str(m.group(1))
        return SetType(inner) if inner else None
    return None


_SINCE_RESERVED_DEP_WORDS = frozenset(
    {
        "and", "or", "not", "implies", "True", "False",
        "we", "have", "by", "from", "the", "for", "all", "exists", "is", "in",
    }
)
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def _split_anonymous_since(line: str) -> tuple[tuple[str, ...], str] | None:
    """Parse an unambiguous anonymous `Since d1, ..., dk, <prop>.` line (no `:`)."""
    if not line.startswith("Since ") or ":" in line:
        return None
    body = line[len("Since ") :].strip()
    if not body:
        return None
    segments: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in body:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth -= 1
            if depth < 0:
                return None
            cur.append(ch)
        elif ch == "," and depth == 0:
            segments.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if depth != 0:
        return None
    segments.append("".join(cur).strip())
    if len(segments) < 2:
        return None
    raw_deps = segments[:-1]
    prop_text = segments[-1]
    if not prop_text:
        return None
    for d in raw_deps:
        if not _IDENT_RE.fullmatch(d) or d in _SINCE_RESERVED_DEP_WORDS:
            return None
    return tuple(raw_deps), prop_text


def parse_discourse(source: str, filename: str = "<discourse>") -> DiscourseParseResult:
    """Parse controlled mathematical discourse into `TheoremAST`."""
    diagnostics: list[Diagnostic] = []
    raw_lines = source.splitlines()

    thm_name = "discourse_theorem"
    binders: list[Binder] = []
    assumptions: list[Assumption] = []
    conclusion: PropExpr | None = None
    top_steps: list[ProofStepAST] = []

    auto_id = 0
    reserved_names: set[str] = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", source))

    def fresh(prefix: str) -> str:
        nonlocal auto_id
        while True:
            auto_id += 1
            cand = f"{prefix}_{auto_id}"
            if cand not in reserved_names:
                reserved_names.add(cand)
                return cand

    # Track nested block context (case split or induction)
    active_block: dict | None = None
    active_branch: list[ProofStepAST] | None = None

    def flush_block() -> None:
        nonlocal active_block, active_branch
        if active_block is None:
            return
        kind = active_block["kind"]
        if kind == "cases":
            then_s = tuple(active_block["then"])
            else_s = tuple(active_block["else"])
            goal = active_block.get("goal")
            if goal is None and then_s and isinstance(then_s[-1], HaveStepAST):
                goal = then_s[-1].prop
            top_steps.append(
                CaseSplitStepAST(
                    condition=active_block["cond"],
                    pos_name=active_block["pos_name"],
                    neg_name=active_block["neg_name"],
                    then_steps=then_s,
                    else_steps=else_s,
                    goal=goal,
                    result_name=fresh("h_cases"),
                    span=active_block["span"],
                )
            )
        elif kind == "induction":
            top_steps.append(
                InductionStepAST(
                    var=active_block["var"],
                    ind_var=active_block["ind_var"],
                    ih_name=active_block["ih_name"],
                    base_steps=tuple(active_block["base"]),
                    step_steps=tuple(active_block["step"]),
                    goal=active_block.get("goal"),
                    result_name=fresh("h_ind"),
                    span=active_block["span"],
                )
            )
        active_block = None
        active_branch = None

    def target_list() -> list[ProofStepAST]:
        return active_branch if active_branch is not None else top_steps

    for lineno, raw in enumerate(raw_lines, start=1):
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith("//"):
            continue
        span = SourceSpan(file=filename, line=lineno, col=1, frontend="discourse", snippet=line)

        if line.rstrip(".") == "QED":
            flush_block()
            continue

        # Theorem <name>:
        m = re.match(r"^Theorem\s+([A-Za-z_][A-Za-z0-9_]*)\s*:?$", line)
        if m:
            thm_name = m.group(1)
            continue

        # Let a, b in Real.  OR  Let a, b : Real.
        m = re.match(r"^Let\s+(.+?)\s+(?:in|:)\s+([A-Za-z0-9_\[\]]+)\.?$", line)
        if m:
            names = [v.strip() for v in m.group(1).split(",") if v.strip()]
            ty = _parse_type_str(m.group(2))
            if ty is None:
                diagnostics.append(
                    Diagnostic(
                        code="UNKNOWN_TYPE",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Unknown mathematical type `{m.group(2)}` in `Let` declaration.",
                        span=span,
                    )
                )
            else:
                for vn in names:
                    binders.append(Binder(vn, ty, span=span))
            continue

        # Assume h1: <prop>.  OR  Assume <prop>.
        m = re.match(r"^Assume\s+(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", line)
        if m:
            aname = m.group(1) or fresh("h_asm")
            prop = _parse_math_prop(m.group(2), filename, lineno, diagnostics)
            if prop is not None:
                assumptions.append(Assumption(aname, prop, span=span))
            continue

        # Goal: <prop>.  OR  Prove: <prop>.
        m = re.match(r"^(?:Goal|Prove)\s*:\s*(.+)$", line)
        if m:
            prop = _parse_math_prop(m.group(1), filename, lineno, diagnostics)
            if prop is not None:
                conclusion = prop
            continue

        # Consider two cases: <cond>.
        m = re.match(r"^Consider\s+two\s+cases\s*:\s*(.+)$", line)
        if m:
            flush_block()
            cond = _parse_math_prop(m.group(1), filename, lineno, diagnostics)
            if cond is not None:
                active_block = {
                    "kind": "cases",
                    "cond": cond,
                    "pos_name": "h_pos",
                    "neg_name": "h_neg",
                    "then": [],
                    "else": [],
                    "span": span,
                }
                active_branch = active_block["then"]
            continue

        # Case 1 (h_pos): ...  / Case 2 (h_neg): ...
        m = re.match(r"^Case\s+([12])(?:\s*\(([A-Za-z_][A-Za-z0-9_]*)\))?\s*:(.*)$", line)
        if m and active_block and active_block["kind"] == "cases":
            idx = m.group(1)
            hname = m.group(2)
            rest = m.group(3).strip()
            if idx == "1":
                if hname:
                    active_block["pos_name"] = hname
                active_branch = active_block["then"]
            else:
                if hname:
                    active_block["neg_name"] = hname
                active_branch = active_block["else"]
            if rest:
                prop = _parse_math_prop(rest, filename, lineno, diagnostics)
                if prop is not None:
                    active_branch.append(HaveStepAST(fresh("h_case"), prop, "auto", span=span))
            continue

        # By induction on <n>:
        m = re.match(r"^By\s+induction\s+on\s+([A-Za-z_][A-Za-z0-9_]*)\s*:?$", line)
        if m:
            flush_block()
            active_block = {
                "kind": "induction",
                "var": m.group(1),
                "ind_var": "k",
                "ih_name": "ih",
                "base": [],
                "step": [],
                "span": span,
            }
            active_branch = active_block["base"]
            continue

        # Base case: ...
        m = re.match(r"^Base\s+case\s*:(.*)$", line)
        if m and active_block and active_block["kind"] == "induction":
            active_branch = active_block["base"]
            rest = m.group(1).strip()
            if rest:
                prop = _parse_math_prop(rest, filename, lineno, diagnostics)
                if prop is not None:
                    active_branch.append(HaveStepAST(fresh("h_base"), prop, "auto", span=span))
            continue

        # Inductive step (k, ih): ...
        m = re.match(
            r"^Inductive\s+step(?:\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\s*\))?\s*:(.*)$",
            line,
        )
        if m and active_block and active_block["kind"] == "induction":
            if m.group(1):
                active_block["ind_var"] = m.group(1)
            if m.group(2):
                active_block["ih_name"] = m.group(2)
            active_branch = active_block["step"]
            rest = m.group(3).strip()
            if rest:
                prop = _parse_math_prop(rest, filename, lineno, diagnostics)
                if prop is not None:
                    active_branch.append(HaveStepAST(fresh("h_step"), prop, "auto", span=span))
            continue

        # By theorem <name>(<args>), <h>: <prop>.
        m = re.match(
            r"^By\s+theorem\s+([A-Za-z_][A-Za-z0-9_.]*)\s*\(([^)]*)\)\s*,\s*(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$",
            line,
        )
        if m:
            thm_ref = m.group(1)
            raw_args = [a.strip() for a in m.group(2).split(",") if a.strip()]
            hname = m.group(3) or fresh("h_thm")
            prop = _parse_math_prop(m.group(4), filename, lineno, diagnostics)
            args: list[Expr] = []
            for ra in raw_args:
                e = _parse_math_expr(ra, filename, lineno, diagnostics)
                if e is not None:
                    args.append(e)
            if prop is not None:
                target_list().append(
                    HaveStepAST(
                        name=hname,
                        prop=prop,
                        justification="theorem",
                        theorem_name=thm_ref,
                        theorem_args=tuple(args),
                        span=span,
                    )
                )
            continue

        # Since h1, h2: <h>: <prop>.  OR  Since h1, h2, <h>: <prop>.
        m = re.match(r"^Since\s+([A-Za-z0-9_,\s]+?)\s*(?:,\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*|:\s*)(.+)$", line)
        if m:
            deps = tuple(d.strip() for d in m.group(1).split(",") if d.strip())
            hname = m.group(2) or fresh("h_since")
            prop = _parse_math_prop(m.group(3), filename, lineno, diagnostics)
            if prop is not None:
                target_list().append(
                    HaveStepAST(name=hname, prop=prop, justification="auto", deps=deps, span=span)
                )
            continue

        # Anonymous Since d1, ..., dk, <prop>. (no `:`, hygienic fresh name)
        anon_since = _split_anonymous_since(line)
        if anon_since is not None:
            deps, prop_text = anon_since
            hname = fresh("h_since")
            prop = _parse_math_prop(prop_text, filename, lineno, diagnostics)
            if prop is not None:
                target_list().append(
                    HaveStepAST(name=hname, prop=prop, justification="auto", deps=deps, span=span)
                )
            continue

        # Contradiction from h1, h2.
        m = re.match(r"^Contradiction(?:\s+from\s+([A-Za-z0-9_,\s]+))?\.?$", line)
        if m:
            deps = tuple(d.strip() for d in (m.group(1) or "").split(",") if d.strip())
            target_list().append(ContradictionStepAST(deps=deps, span=span))
            continue

        # Certify h: <prop>.  OR  Certify: <prop>.
        m = re.match(r"^Certify\s+(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?:?\s*(.+)$", line)
        if m:
            hname = m.group(1) or fresh("h_cert")
            prop = _parse_math_prop(m.group(2), filename, lineno, diagnostics)
            if prop is not None:
                target_list().append(CertifyStepAST(name=hname, prop=prop, span=span))
            continue

        # Therefore h: <prop>.  OR  Therefore <prop>.
        m = re.match(r"^Therefore\s+(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", line)
        if m:
            hname = m.group(1) or fresh("h_therefore")
            prop = _parse_math_prop(m.group(2), filename, lineno, diagnostics)
            if prop is not None:
                target_list().append(HaveStepAST(name=hname, prop=prop, justification="auto", span=span))
            continue

        # Note / Have h: <prop>.
        m = re.match(r"^Have\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$", line)
        if m:
            hname = m.group(1)
            prop = _parse_math_prop(m.group(2), filename, lineno, diagnostics)
            if prop is not None:
                target_list().append(HaveStepAST(name=hname, prop=prop, justification="auto", span=span))
            continue

        diagnostics.append(
            Diagnostic(
                code="UNRECOGNIZED_DISCOURSE",
                severity=DiagnosticSeverity.ERROR,
                message=f"Unrecognized controlled mathematical discourse statement: `{line}`.",
                span=span,
                repair_hint="Start lines with Theorem, Let, Assume, Goal, Have, Since, By theorem, Therefore, Consider two cases, By induction on, Contradiction, Certify, or QED.",
            )
        )

    flush_block()

    if conclusion is None:
        if top_steps and isinstance(top_steps[-1], (HaveStepAST, CertifyStepAST)):
            conclusion = top_steps[-1].prop
        elif top_steps and isinstance(top_steps[-1], (CaseSplitStepAST, InductionStepAST)) and top_steps[-1].goal is not None:
            conclusion = top_steps[-1].goal
        else:
            diagnostics.append(
                Diagnostic(
                    code="MISSING_CONCLUSION",
                    severity=DiagnosticSeverity.ERROR,
                    message="Controlled discourse proof has no `Goal:` or concluding `Therefore` proposition.",
                    span=SourceSpan(file=filename, line=1, col=1, frontend="discourse"),
                )
            )

    if any(d.severity == DiagnosticSeverity.ERROR for d in diagnostics) or conclusion is None:
        return DiscourseParseResult(None, diagnostics)

    return DiscourseParseResult(
        TheoremAST(
            name=thm_name,
            binders=tuple(binders),
            assumptions=tuple(assumptions),
            conclusion=conclusion,
            steps=tuple(top_steps),
            frontend="discourse",
            source_text=source,
            span=SourceSpan(file=filename, line=1, col=1, frontend="discourse"),
        ),
        diagnostics,
    )
