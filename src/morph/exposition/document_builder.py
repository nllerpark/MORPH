"""Level 6 Project-Level Mathematical Document Generator.

Given a collection of reverse-compiled verified Lean declarations:
1. Builds the internal declaration dependency graph.
2. Computes an admissible topological exposition order (lemmas before principal theorem).
3. Generates a structured mathematical LaTeX or Markdown document containing:
   - Mathematical Setting & Notation
   - Preliminary Results & Main Lemmas
   - Principal Theorem & Proofs
   - Computational Certificates (if any)
   - Dependency Appendix
   - Formal Verification Provenance Appendix

Strictly forbids fabricating research motivation, historical claims, novelty claims,
literature citations, or missing mathematical arguments!
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass, field
from typing import Any

from .tex_emitter import _escape_tex_text


@dataclass
class ProjectDocumentResult:
    """Generated Level 6 project exposition artifact with dependency order & provenance."""

    title: str
    root_theorem: str | None
    exposition_order: list[str]
    tex_document: str
    markdown_document: str
    dependency_edges: list[tuple[str, str]] = field(default_factory=list)
    provenance_manifest: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "title": self.title,
            "root_theorem": self.root_theorem,
            "exposition_order": list(self.exposition_order),
            "dependency_edges": [list(e) for e in self.dependency_edges],
            "provenance_manifest": dict(self.provenance_manifest),
        }


def compute_exposition_order(items: list[Any], root_theorem: str | None = None) -> tuple[list[Any], list[tuple[str, str]]]:
    """Topologically order verified declarations so dependencies precede theorems that cite them."""
    by_name = {it.extracted.name: it for it in items}
    names = [it.extracted.name for it in items]
    indeg: dict[str, int] = {n: 0 for n in names}
    adj: dict[str, list[str]] = defaultdict(list)
    edges: list[tuple[str, str]] = []

    for it in items:
        dst = it.extracted.name
        deps = set(it.extracted.proof_deps) | set(it.extracted.type_deps)
        for src in names:
            if src != dst and src in deps:
                adj[src].append(dst)
                indeg[dst] += 1
                edges.append((src, dst))

    q = deque([n for n in names if indeg[n] == 0])
    ordered_names: list[str] = []
    while q:
        u = q.popleft()
        ordered_names.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    for n in names:
        if n not in ordered_names:
            ordered_names.append(n)

    # Ensure root_theorem (if specified and leaf/sink) appears last among principal results
    if root_theorem and root_theorem in ordered_names and not adj.get(root_theorem):
        ordered_names.remove(root_theorem)
        ordered_names.append(root_theorem)

    return [by_name[n] for n in ordered_names], edges


def build_project_document(
    items: list[Any],
    *,
    title: str = "MORPH Verified Mathematical Exposition",
    root_theorem: str | None = None,
) -> ProjectDocumentResult:
    """Generate a complete Level 6 LaTeX & Markdown mathematical exposition document."""
    ordered, edges = compute_exposition_order(items, root_theorem=root_theorem)
    order_names = [it.extracted.name for it in ordered]

    # Partition into Definitions, Preliminary/Main Lemmas, Principal Theorem, and Computational Certificates
    defs = [it for it in ordered if it.extracted.kind == "defn"]
    thms = [it for it in ordered if it.extracted.kind != "defn"]
    principal = None
    if root_theorem:
        for it in thms:
            if it.extracted.name == root_theorem:
                principal = it
                break
    if principal is None and thms:
        principal = thms[-1]
    lemmas = [it for it in thms if it is not principal]
    comp_certs = [it for it in ordered if it.derivation.uses_computational]

    # Collect unique typeclass assumptions across the project for Mathematical Setting
    all_tcs: list[str] = []
    for it in ordered:
        for tc in it.decoded.typeclass_constraints:
            r = tc.render_ir()
            if r not in all_tcs:
                all_tcs.append(r)

    # ------------------------------------------------------------------
    # Build LaTeX Document
    # ------------------------------------------------------------------
    tex: list[str] = [
        r"\documentclass[11pt]{article}",
        r"\usepackage{amsmath,amssymb,amsthm}",
        r"\newtheorem{theorem}{Theorem}[section]",
        r"\newtheorem{lemma}[theorem]{Lemma}",
        r"\newtheorem{definition}[theorem]{Definition}",
        r"\newtheorem{remark}[theorem]{Remark}",
        rf"\title{{{_escape_tex_text(title)}}}",
        r"\author{Generated deterministically by MORPH Round 5 Reverse Compiler}",
        r"\date{}",
        r"\begin{document}",
        r"\maketitle",
        r"\begin{abstract}",
        r"This document is a deterministic, machine-verified mathematical exposition generated directly "
        r"from elaborated Lean 4 declarations without LLM proof synthesis. No research motivation, "
        r"historical commentary, or literature citations have been fabricated.",
        r"\end{abstract}",
        "",
        r"\section{Mathematical Setting and Notation}",
        rf"This exposition covers {len(ordered)} verified Lean 4 declaration(s) in dependency-admissible order.",
    ]
    if all_tcs:
        tex.append("Active structural/typeclass hypotheses across declarations: " + ", ".join(rf"\texttt{{{_escape_tex_text(c)}}}" for c in all_tcs[:12]) + ".")

    if defs:
        tex.append("\n\\section{Definitions}")
        for it in defs:
            tex.append(it.tex_output)

    if lemmas:
        tex.append("\n\\section{Preliminary Results and Main Lemmas}")
        for it in lemmas:
            tex.append(it.tex_output)
            tex.append("")

    if principal is not None:
        tex.append("\n\\section{Principal Theorem}")
        tex.append(principal.tex_output)

    if comp_certs:
        tex.append("\n\\section{Computational Certificates}")
        tex.append(r"\begin{itemize}")
        for it in comp_certs:
            tex.append(rf"\item \texttt{{{_escape_tex_text(it.extracted.name)}}}: verified computational certificate (\texttt{{{it.extracted.statement_digest[:12]}}}).")
        tex.append(r"\end{itemize}")

    tex.append("\n\\appendix")
    tex.append(r"\section{Dependency Appendix}")
    if edges:
        tex.append(r"\begin{itemize}")
        for src, dst in edges:
            tex.append(rf"\item \texttt{{{_escape_tex_text(src)}}} $\longrightarrow$ \texttt{{{_escape_tex_text(dst)}}}")
        tex.append(r"\end{itemize}")
    else:
        tex.append("All included declarations are mutually independent (external library dependencies listed in Section B).")

    tex.append("\n\\section{Formal Verification Provenance Appendix}")
    tex.append(r"\begin{tabular}{llll}")
    tex.append(r"\textbf{Declaration} & \textbf{Status} & \textbf{Axioms} & \textbf{Stmt Digest} \\ \hline")
    for it in ordered:
        ax_s = ", ".join(it.extracted.axioms) if it.extracted.axioms else "none"
        tex.append(
            rf"\texttt{{{_escape_tex_text(it.extracted.name)}}} & "
            rf"\texttt{{{_escape_tex_text(it.trust.highest_status().value)}}} & "
            rf"\texttt{{{_escape_tex_text(ax_s)}}} & "
            rf"\texttt{{{it.extracted.statement_digest[:12]}}} \\"
        )
    tex.append(r"\end{tabular}")
    tex.append(r"\end{document}")

    # ------------------------------------------------------------------
    # Build Markdown Document
    # ------------------------------------------------------------------
    md: list[str] = [
        f"# {title}",
        "",
        "> Deterministically generated by MORPH Round 5 Reverse Compiler from verified Lean 4 declarations (zero LLM proof synthesis; zero fabricated motivation or citations).",
        "",
        "## 1. Exposition Order & Dependencies",
        f"- **Declarations**: {len(ordered)} (`{' -> '.join(order_names)}`)",
        f"- **Internal Dependency Edges**: {len(edges)}",
        "",
    ]
    for it in ordered:
        md.append(it.markdown_output)
        md.append("\n---\n")

    md.append("## Formal Verification Provenance Appendix")
    md.append("| Declaration | Kind | Status | Clean Axioms | Statement Digest |")
    md.append("|-------------|------|--------|--------------|------------------|")
    for it in ordered:
        md.append(
            f"| `{it.extracted.name}` | `{it.extracted.kind}` | `{it.trust.highest_status().value}` | "
            f"`{it.extracted.clean_axioms}` | `{it.extracted.statement_digest[:12]}` |"
        )

    manifest = {
        "title": title,
        "root_theorem": principal.extracted.name if principal else root_theorem,
        "exposition_order": order_names,
        "dependency_edges": [list(e) for e in edges],
        "declarations": [it.sync_manifest for it in ordered],
    }

    return ProjectDocumentResult(
        title=title,
        root_theorem=principal.extracted.name if principal else root_theorem,
        exposition_order=order_names,
        tex_document="\n".join(tex),
        markdown_document="\n".join(md),
        dependency_edges=edges,
        provenance_manifest=manifest,
    )
