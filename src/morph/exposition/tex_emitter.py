"""Deterministic Mathematical TeX Exposition Backend (Levels 1–5).

Supports:
- Level 1 (`statement`): Theorem/definition statement rendering ONLY (explicitly labeled NOT a proof)
- Level 2 (`dependency`): Statement + assumptions + typeclass constraints + verified dependencies
- Level 3 (`structured-proof`): Full scoped derivation with numbered steps & explicit justifications
- Level 4 (`exposition`): Certified compressed human-readable theorem & proof (`\\begin{theorem} ... \\begin{proof}`)
- Level 5 (`audit`): Expanded audit proof with coercions, semantic hazards, axioms, certificates, and provenance

Preserves every mathematical domain, quantifier order, hypothesis, strict/non-strict inequality,
constant, binder scope, typeclass assumption, and opaque-term warning.
Embeds a traceable `% MORPH_SYNC_MANIFEST: {...}` header for formal synchronization.
"""

from __future__ import annotations

import json
import re
from typing import Any

from ..linguistics.discourse_generation import GeneratedDiscourse
from ..linguistics.semantic_generation import prop_to_tex, type_to_tex
from ..reverse.expression_decoder import DecodedStatement
from ..reverse.lean_environment import ExtractedDeclaration
from ..reverse.proof_term_decoder import DerivStep, ScopedDerivation
from ..reverse.status import ReconstructionKind, ReverseTrustLedger


def _escape_tex_text(s: str) -> str:
    # Convert inline code backticks `foo` -> \texttt{foo} cleanly before escaping
    def _esc_plain(t: str) -> str:
        t = t.replace("_", r"\_").replace("&", r"\&").replace("%", r"\%").replace("#", r"\#")
        t = t.replace("^", r"\^{}")
        t = t.replace("≤", r"$\leq$").replace("≥", r"$\geq$").replace("≠", r"$\neq$")
        t = t.replace("¬", r"$\neg$").replace("→", r"$\to$").replace("∧", r"$\land$").replace("∨", r"$\lor$")
        return t

    def _repl(m: re.Match[str]) -> str:
        inner = m.group(1).replace("_", r"\_").replace("&", r"\&").replace("%", r"\%").replace("#", r"\#").replace("^", r"\^{}")
        return rf"\texttt{{{inner}}}"

    parts = re.split(r"(`[^`]+`)", s)
    out: list[str] = []
    for p in parts:
        if len(p) >= 2 and p.startswith("`") and p.endswith("`"):
            out.append(_repl(re.match(r"`([^`]+)`", p)))  # type: ignore[arg-type]
        else:
            out.append(_esc_plain(p))
    return "".join(out)


def _format_binders_tex(decoded: DecodedStatement) -> str:
    if not decoded.binders:
        return ""
    groups: list[tuple[list[str], str]] = []
    for b in decoded.binders:
        tt = type_to_tex(b.ty)
        if groups and groups[-1][1] == tt:
            groups[-1][0].append(b.name)
        else:
            groups.append(([b.name], tt))
    parts = [f"${', '.join(ns)} \\in {tt}$" for ns, tt in groups]
    return "For every " + " and ".join(parts) + ", "


def _format_typeclasses_tex(decoded: DecodedStatement) -> str:
    if not decoded.typeclass_constraints:
        return ""
    items = [
        rf"\mathrm{{{_escape_tex_text(tc.class_name)}}}({', '.join(_escape_tex_text(a) for a in tc.args)})"
        for tc in decoded.typeclass_constraints
    ]
    return "Let " + ", ".join(f"${it}$" for it in items) + ". "


def _render_steps_tex(steps: list[DerivStep], level: str, *, in_list: bool = False) -> list[str]:
    lines: list[str] = []
    for st in steps:
        if level == "exposition" and st.rule in ("intro_var", "intro_hyp"):
            continue
        badge = ""
        if level in ("structured-proof", "audit"):
            badge = f" \\emph{{[{_escape_tex_text(st.kind.value)}]}}"
        if st.is_classical:
            badge += r" \emph{[classical]}"
        if st.is_computational:
            badge += r" \emph{[computational certificate]}"

        item_prefix = r"\item " if in_list else ""
        if st.branches:
            lines.append(rf"{item_prefix}{_escape_tex_text(st.statement)}. {_escape_tex_text(st.justification)}{badge}")
            lines.append(r"\begin{itemize}")
            for lbl, br in zip(st.branch_labels, st.branches):
                lines.append(rf"\item \textbf{{{_escape_tex_text(lbl)}}}:")
                br_lines = _render_steps_tex(br, level, in_list=True)
                if br_lines:
                    lines.append(r"\begin{enumerate}")
                    lines.extend(br_lines)
                    lines.append(r"\end{enumerate}")
                else:
                    lines.append(r"Closed directly in branch scope.")
            lines.append(r"\end{itemize}")
        elif st.witness is not None:
            lines.append(
                rf"{item_prefix}Exhibit witness ${st.witness}$. {_escape_tex_text(st.justification)}{badge}"
            )
        else:
            claim_s = _escape_tex_text(st.statement)
            just_s = _escape_tex_text(st.justification)
            if level == "exposition" and not in_list:
                lines.append(f"{just_s} In particular, {claim_s}.{badge}")
            else:
                lines.append(rf"{item_prefix}{just_s} Hence {claim_s}.{badge}")
    return lines


def emit_exposition_tex(
    extracted: ExtractedDeclaration,
    decoded: DecodedStatement,
    derivation: ScopedDerivation,
    discourse: GeneratedDiscourse,
    trust: ReverseTrustLedger,
    *,
    level: str = "exposition",
    sync_manifest: dict[str, Any] | None = None,
) -> str:
    """Emit deterministic mathematical LaTeX at Levels 1–5."""
    out: list[str] = []
    if sync_manifest is not None:
        out.append("% MORPH_SYNC_MANIFEST: " + json.dumps(sync_manifest, sort_keys=True, separators=(",", ":")))
    out.append(f"% MORPH Reverse Compilation Level: {level}")
    out.append(f"% Verification Status: {trust.highest_status().value}")

    env_kind = "definition" if extracted.kind == "defn" else "theorem"
    safe_label = extracted.name.replace(".", "_").replace(" ", "_")
    out.append(rf"\begin{{{env_kind}}}[{_escape_tex_text(extracted.name)}]\label{{thm:{safe_label}}}")

    tc_str = _format_typeclasses_tex(decoded)
    bind_str = _format_binders_tex(decoded)
    if tc_str:
        out.append(tc_str)

    if decoded.assumptions:
        asm_tex = ", ".join(rf"({a.name})\; ${prop_to_tex(a.prop)}$" for a in decoded.assumptions)
        out.append(f"{bind_str}assume {asm_tex}. Then")
    elif bind_str:
        out.append(f"{bind_str}we have")

    if decoded.conclusion is not None:
        out.append(r"\[")
        out.append(f"  {prop_to_tex(decoded.conclusion)}.")
        out.append(r"\]")
    else:
        out.append(rf"\texttt{{{_escape_tex_text(extracted.type_pp)}}}")

    if decoded.opaque_terms:
        op_list = ", ".join(_escape_tex_text(t) for t in decoded.opaque_terms)
        out.append(rf"\noindent\emph{{Note (Opaque Terms Preserved):}} {op_list}.")

    out.append(rf"\end{{{env_kind}}}")

    # Level 1: Statement rendering ONLY (explicit disclaimer: NOT a proof!)
    if level == "statement":
        out.append(r"% Level 1 (Statement Rendering Only): no proof reconstruction is claimed.")
        return "\n".join(out)

    # Level 2: Dependency explanation ONLY (explicitly NOT a complete proof!)
    if level == "dependency":
        out.append(r"\begin{remark}[Verified Dependencies — Statement \& Dependency View Only]")
        if derivation.cited_theorems:
            refs = ", ".join(rf"\texttt{{{_escape_tex_text(t)}}}" for t in derivation.cited_theorems)
            out.append(f"Verified referenced declarations: {refs}.")
        else:
            out.append("No external library lemmas beyond core logical rules.")
        if extracted.axioms:
            axs = ", ".join(rf"\texttt{{{_escape_tex_text(a)}}}" for a in extracted.axioms)
            out.append(f" Kernel axioms: {axs}.")
        out.append(r"\end{remark}")
        return "\n".join(out)

    # Levels 3, 4, 5: Proof environment
    proof_title = {
        "structured-proof": f"Structured Proof ({_escape_tex_text(derivation.primary_kind.value)})",
        "exposition": "Proof",
        "audit": f"Detailed Audit Proof ({_escape_tex_text(derivation.primary_kind.value)})",
    }.get(level, "Proof")

    out.append(rf"\begin{{proof}}[{proof_title}]")

    if not extracted.has_value:
        out.append(
            rf"Proof body for \texttt{{{_escape_tex_text(extracted.name)}}} is unavailable in the extracted Lean environment; "
            r"this declaration is preserved as a verified opaque theorem reference."
        )
    else:
        if level == "exposition":
            # Concise human-readable proof paragraph(s)
            body_lines = _render_steps_tex(derivation.steps, level="exposition")
            if body_lines:
                out.extend(body_lines)
            if decoded.conclusion is not None and not discourse.discourse_notes:
                out.append(rf"Therefore ${prop_to_tex(decoded.conclusion)}$.")
        else:
            body_list = _render_steps_tex(derivation.steps, level=level, in_list=True)
            if body_list:
                out.append(r"\begin{enumerate}")
                out.extend(body_list)
                out.append(r"\end{enumerate}")
        # Round 6 (OB-R5-02/OB-R5-04 honesty): when the derivation could not be
        # fully expressed, the exposition says so explicitly instead of closing
        # with an unjustified "Therefore ...".
        if discourse.discourse_notes:
            out.append(r"\begin{remark}[Derivation Note]")
            for n in discourse.discourse_notes:
                out.append(rf"{_escape_tex_text(n)}.")
            out.append(
                r"The statement above is independently certified and the original Lean "
                r"proof remains kernel-verified; no complete derivation trace is claimed."
            )
            out.append(r"\end{remark}")

    # Level 5: Detailed Audit Metadata
    if level == "audit":
        out.append(r"\paragraph{Audit Provenance.}")
        out.append(r"\begin{itemize}")
        out.append(rf"\item \textbf{{Lean Declaration}}: \texttt{{{_escape_tex_text(extracted.name)}}} ({extracted.kind}, profile \texttt{{{extracted.profile}}})")
        out.append(rf"\item \textbf{{Toolchain}}: \texttt{{{_escape_tex_text(extracted.toolchain)}}}")
        out.append(rf"\item \textbf{{Kernel Axioms}}: \texttt{{{_escape_tex_text(', '.join(extracted.axioms) if extracted.axioms else 'none')}}} (clean={extracted.clean_axioms})")
        out.append(rf"\item \textbf{{Reconstruction Mode}}: \texttt{{{_escape_tex_text(derivation.primary_kind.value)}}}")
        out.append(rf"\item \textbf{{Status}}: \texttt{{{_escape_tex_text(trust.highest_status().value)}}}")
        if decoded.semantic_hazards:
            hz = ", ".join(_escape_tex_text(h) for h in decoded.semantic_hazards)
            out.append(rf"\item \textbf{{Semantic Hazards Noted}}: \texttt{{{hz}}}")
        if derivation.cited_theorems:
            ct = ", ".join(_escape_tex_text(t) for t in derivation.cited_theorems)
            out.append(rf"\item \textbf{{Referenced Mathematical Results}}: \texttt{{{ct}}}")
        out.append(rf"\item \textbf{{Digests}}: stmt=\texttt{{{extracted.statement_digest[:12]}}}, deps=\texttt{{{extracted.dependency_digest[:12]}}}")
        out.append(r"\end{itemize}")

    out.append(r"\end{proof}")
    return "\n".join(out)
