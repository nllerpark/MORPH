# MORPH Round 5 — Project-Level Mathematical Document Generation (Level 6)

**Epistemic Status**: `IMPLEMENTED ALGORITHM` (`src/morph/exposition/document_builder.py`) + Concrete Generated Artifacts (`benchmarks/round5_artifacts/`)

## 1. Pipeline & Strict Anti-Fabrication Policy

`build_project_document` (`morph document`) transforms any collection of verified Lean 4 declarations into a complete structured LaTeX (`\documentclass{article}`) and Markdown exposition:
1. Extracts elaborated statements, dependencies (`type_deps`, `proof_deps`), and kernel axioms from `Lean.Environment`.
2. Constructs the internal directed dependency graph and computes an admissible topological exposition order (`compute_exposition_order`, placing helper lemmas strictly before theorems that depend on them, verified in `test_05_project_document_dependency_order_and_sync`).
3. Emits structured sections:
   - Mathematical Setting and Notation (aggregated structural/typeclass hypotheses)
   - Definitions (when present)
   - Preliminary Results and Main Lemmas
   - Principal Theorem
   - Computational Certificates (when present)
   - Dependency Appendix (explicit directed edges)
   - Formal Verification Provenance Appendix (declaration, status, axioms, statement digest)
4. **Zero Fabrication Guarantee**: Never invents research motivation, historical narratives, novelty claims, literature citations, or missing mathematical arguments. Human authors add narrative motivation separately around the verified exposition artifact.

## 2. Generated Artifacts on Disk
- `benchmarks/round5_artifacts/project_exposition.tex`
- `benchmarks/round5_artifacts/project_exposition.md`
- `benchmarks/round5_artifacts/project_manifest.json`
