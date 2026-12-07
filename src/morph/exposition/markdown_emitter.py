"""Deterministic Markdown Mathematical Exposition Backend (Levels 1–5)."""

from __future__ import annotations

import json
from typing import Any

from ..linguistics.discourse_generation import GeneratedDiscourse
from ..linguistics.semantic_generation import prop_to_tex, type_to_tex
from ..reverse.expression_decoder import DecodedStatement
from ..reverse.lean_environment import ExtractedDeclaration
from ..reverse.proof_term_decoder import DerivStep, ScopedDerivation
from ..reverse.status import ReverseTrustLedger


def _render_steps_md(steps: list[DerivStep], level: str, indent: str = "") -> list[str]:
    out: list[str] = []
    for idx, st in enumerate(steps, start=1):
        if level == "exposition" and st.rule in ("intro_var", "intro_hyp"):
            continue
        tags: list[str] = []
        if level in ("structured-proof", "audit"):
            tags.append(st.kind.value)
        if st.is_classical:
            tags.append("classical")
        if st.is_computational:
            tags.append("computational")
        tag_s = f" `[{', '.join(tags)}]`" if tags else ""
        if st.witness is not None:
            out.append(f"{indent}{idx}. Exhibit witness `${st.witness}$`. {st.justification}{tag_s}")
        else:
            out.append(f"{indent}{idx}. {st.justification} Hence {st.statement}.{tag_s}")
        if st.branches:
            for lbl, br in zip(st.branch_labels, st.branches):
                out.append(f"{indent}   - **{lbl}**:")
                out.extend(_render_steps_md(br, level, indent=indent + "     "))
    return out


def emit_exposition_markdown(
    extracted: ExtractedDeclaration,
    decoded: DecodedStatement,
    derivation: ScopedDerivation,
    discourse: GeneratedDiscourse,
    trust: ReverseTrustLedger,
    *,
    level: str = "exposition",
    sync_manifest: dict[str, Any] | None = None,
) -> str:
    """Emit deterministic human-readable Markdown mathematical exposition (Levels 1–5)."""
    lines: list[str] = []
    if sync_manifest is not None:
        lines.append(f"<!-- MORPH_SYNC_MANIFEST: {json.dumps(sync_manifest, sort_keys=True, separators=(',', ':'))} -->")

    title_kind = "Definition" if extracted.kind == "defn" else "Theorem"
    lines.append(f"## {title_kind} `{extracted.name}`")
    lines.append(f"- **Exposition Level**: `{level}` | **Status**: `{trust.highest_status().value}` | **Kernel Clean Axioms**: `{extracted.clean_axioms}`")
    lines.append("")

    if decoded.typeclass_constraints:
        tcs = ", ".join(f"`{tc.render_ir()}`" for tc in decoded.typeclass_constraints)
        lines.append(f"**Structural Assumptions**: {tcs}")
    if decoded.binders:
        bs = ", ".join(f"${b.name} \\in {type_to_tex(b.ty)}$" for b in decoded.binders)
        lines.append(f"**Quantified Variables**: For every {bs}")
    if decoded.assumptions:
        lines.append("**Hypotheses**:")
        for a in decoded.assumptions:
            lines.append(f"- `({a.name})`: ${prop_to_tex(a.prop)}$")
    if decoded.conclusion is not None:
        lines.append(f"\n**Statement**:\n$$\n{prop_to_tex(decoded.conclusion)}\n$$")
    else:
        lines.append(f"\n**Elaborated Lean Type**: `{extracted.type_pp}`")

    if decoded.opaque_terms:
        lines.append(f"\n> **Opaque Terms Preserved**: `{', '.join(decoded.opaque_terms)}`")

    if level == "statement":
        lines.append("\n*Level 1 (Statement Rendering Only): no proof reconstruction is claimed.*")
        return "\n".join(lines)

    if level == "dependency":
        lines.append("\n### Verified Dependencies")
        lines.append(f"- **Referenced Declarations**: {', '.join(f'`{t}`' for t in derivation.cited_theorems) or 'None (core logic only)'}")
        lines.append(f"- **Kernel Axioms**: {', '.join(f'`{a}`' for a in extracted.axioms) or 'None'}")
        lines.append("\n*Level 2 (Dependency View Only): not a complete proof.*")
        return "\n".join(lines)

    lines.append(f"\n### Proof (`{derivation.primary_kind.value}`)")
    if not extracted.has_value:
        lines.append(f"Proof body for `{extracted.name}` is unavailable; preserved as a verified opaque theorem reference.")
    else:
        lines.extend(_render_steps_md(derivation.steps, level=level))

    # Round 6 (OB-R5-02/OB-R5-04 honesty): explicit derivation-note disclosure.
    if discourse.discourse_notes:
        lines.append("\n> **Derivation Note**:")
        for n in discourse.discourse_notes:
            lines.append(f"> - {n}.")
        lines.append(
            "> - The statement above is independently certified and the original Lean proof "
            "remains kernel-verified; no complete derivation trace is claimed."
        )

    if level == "audit":
        lines.append("\n### Detailed Verification Audit")
        lines.append(f"- **Profile**: `{extracted.profile}` (`{extracted.toolchain}`)")
        lines.append(f"- **Axioms**: `{extracted.axioms}` (classical={extracted.is_classical})")
        lines.append(f"- **Semantic Hazards**: `{decoded.semantic_hazards}`")
        lines.append(f"- **Digests**: stmt=`{extracted.statement_digest}`, proof=`{extracted.proof_digest}`, deps=`{extracted.dependency_digest}`")

    return "\n".join(lines)
