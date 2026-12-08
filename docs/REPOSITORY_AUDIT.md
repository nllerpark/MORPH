# MORPH Repository Hygiene, Security & Privacy Audit (`v0.5.0`)

**Audit Date**: 2026-12-07 UTC
**Target Visibility**: **PRIVATE** (`nllerpark/MORPH` on GitHub; unpublished mathematical research)

---

> **Update (2026-12-08)**: This document is a point-in-time historical audit record (`v0.5.0`).
> Its findings below are preserved verbatim. Subsequent author-authorized changes — flipping
> repository visibility to **public** and selecting the **BSD 3-Clause License** — are recorded
> in the addendum at the end of this file and in `docs/RELEASE_PREVIEW.md`.

## 1. Repository Hygiene Audit
- **Files Staged for Tracking**: ~244 clean source, proof, test, benchmark, example, and documentation files (zero local build caches).
- **Explicitly Excluded via `.gitignore`**:
  - Lean build outputs: `.lake/`, `*.olean`, `*.ilean`, `*.trace`, `*.hash`
  - Python caches & environments: `__pycache__/`, `*.py[cod]`, `.venv/`, `.pytest_cache/`, `.mypy_cache/`
  - MORPH local cache: `.morph_cache/`
  - TeX build artifacts: `*.aux`, `*.log`, `*.pdf`, `*.toc`, `*.out`
  - OS/editor/secret files: `.DS_Store`, `.env`, `.env.*`, `*.pem`, `*.key`, `credentials.json`
- **Large Binary Artifacts (> 500 KB)**: **0 found** among tracked/staged files. Largest tracked JSON file is `benchmarks/round4_experiment_results.json` (`160 KB`). Git LFS is not needed and not enabled.
- **Preserved Compact Reproducibility Artifacts**: All Round 2–5 JSON benchmark/ablation records (`benchmarks/*.json`), frozen Round 1/3/4 baseline manifests (`research/state/*.json`), and representative generated TeX/Markdown artifacts (`benchmarks/round5_artifacts/`, `examples/`).

## 2. Security & Privacy Audit
- **Secret / Credential Scan** (regex scan over all non-ignored files for GitHub PATs `ghp_`/`gho_`/`github_pat_`, OpenAI keys `sk-`, AWS keys `AKIA`, and PEM private key headers): **0 hits**.
- **Unrelated Private Research Isolation**: Verified **zero** files, imports, or copies of unrelated Yang–Mills or GRH research repositories exist in MORPH. Cross-theory audit (`docs/ROUND4_PRISM_INTEGRATION.md`) documents only factual PRISM integration and explicit obstructions for non-applicable local theories.
- **Public-Facing Documentation Path Audit**: Verified **0 occurrences** of absolute machine-specific paths (`/Users/...`) in `README.md`, `CHANGELOG.md`, `CONTRIBUTING.md`, `SECURITY.md`, `CITATION.cff`, `docs/DOCUMENTATION_INDEX.md`, `docs/THEOREM_INVENTORY.md`, `docs/installation.md`, `docs/quickstart.md`, `docs/cli_reference.md`, `docs/verification_model.md`, `docs/experimental_results.md`, `docs/limitations.md`, and `docs/reproducibility.md`.
- **Internal Markdown Link Audit**: Checked **85 internal links** across root and `docs/*.md` files — **0 broken links** once `docs/RELEASE_VERIFICATION.md` and `docs/REPOSITORY_AUDIT.md` are in place (re-verified below).
- **Visibility & Release Policy**: Repository must remain **PRIVATE**. No public release, GitHub Pages, public package, public mirror, or Zenodo deposit created.

## 3. Intellectual Property & Licensing Status
- **Author**: Park Junhu (no coauthors invented).
- **License**: No open-source license file added; licensing remains undecided pending explicit author authorization (`README.md`, `CITATION.cff`).
- **Citation Metadata**: `CITATION.cff` created with verified author/title/version only (no invented DOI, ORCID, venue, or affiliation).

---

## Addendum — 2026-12-08 (post-audit, author-authorized changes)

This addendum records changes that occurred after the `v0.5.0` audit above. The
original audit findings are preserved unchanged as a historical record.

- **Visibility**: On explicit author authorization, repository `nllerpark/MORPH`
  was flipped from **private** to **public** as an independent public research
  preview. The earlier "must remain PRIVATE" policy (§2) reflected the
  pre-authorization state and is superseded by this authorization.
- **License**: The author selected the **BSD 3-Clause License**. A `LICENSE`
  file (© 2026 Park Junhu) was added, and README/documentation licensing
  statements were updated from "licensing undecided / all rights reserved".
- **Positioning**: MORPH is positioned as an independent mathematical compiler
  research project ("Toward an LLVM for Mathematics"); it is not a companion to
  any RH/GRH manuscript.
- Full positioning, GitHub metadata, and publication receipt:
  `docs/RELEASE_PREVIEW.md`.
