# MORPH Round 5 — Deterministic Mathematical TeX Generation (Levels 1–6)

**Epistemic Status**: `IMPLEMENTED ALGORITHM` (`src/morph/exposition/tex_emitter.py`, `markdown_emitter.py`, `document_builder.py`)

## 1. Six Mathematically Distinguished Exposition Modes

| Level | CLI Flag | Contents | Explicit Epistemic Boundary |
|-------|----------|----------|-----------------------------|
| **Level 1** | `--level statement` | `\begin{theorem} ... \end{theorem}` / `\begin{definition}` with typeclasses, binders, assumptions, conclusion | Explicitly labeled `% Level 1 (Statement Rendering Only): no proof reconstruction is claimed.` |
| **Level 2** | `--level dependency` | Level 1 + `\begin{remark}[Verified Dependencies]` listing verified referenced declarations & kernel axioms | Explicitly labeled statement & dependency view only (NOT a complete proof) |
| **Level 3** | `--level structured-proof` | Full uncompressed scoped derivation (`\begin{enumerate}` + nested branch `\begin{itemize}`) with `[ReconstructionKind]` badges | Preserves every intermediate step & branch discharge explicitly |
| **Level 4** | `--level exposition` | Certified compressed human-readable `\begin{theorem} ... \begin{proof}` suitable for a mathematically trained reader | Compresses administrative binder echoes & duplicate steps (-44.6% steps, -20.0% TeX bytes across 104 decls) while preserving PRISM sufficiency (0.9979) |
| **Level 5** | `--level audit` | Expanded proof + `Audit Provenance` appendix (toolchain, axioms, semantic hazards, opaque terms, digests) | Full auditability for formal-methods review |
| **Level 6** | `morph document` | Complete `\documentclass{article}` document over a dependency-ordered project collection | Zero fabricated motivation, history, or literature citations |

## 2. Preserved Mathematical Invariants
- All mathematical domains (`\mathbb{N}, \mathbb{Z}, \mathbb{Q}, \mathbb{R}, \mathbb{C}`), quantifier order, hypotheses, strict vs non-strict inequalities, constants, typeclass assumptions (`\mathrm{Semiring}(R)`, `\mathrm{FiniteDimensional}`), classical markers (`[classical]`), computational certificate markers (`[computational certificate]`), and opaque terms (`Opaque Terms Preserved`) are strictly preserved.
- Every TeX output embeds `% MORPH_SYNC_MANIFEST: {...}` for formal synchronization (`morph sync`, `morph audit-exposition`).
- Concrete generated artifact on disk: `benchmarks/round5_artifacts/project_exposition.tex` and `benchmarks/round5_artifacts/project_exposition.md`.
