# MORPH Release Verification Record (`v0.5.0`)

**Milestone**: `v0.5.0` (Private Round 5 Research Consolidation)
**Author**: Park Junhu
**Verification Date**: 2026-12-07 UTC
**Machine-Readable Manifest**: `research/state/RELEASE_MANIFEST_v0.5.0.json`

---

## 1. Verified Environment & Toolchains

| Component | Measured Version / Spec |
|-----------|-------------------------|
| Hardware | Apple M4 Max (arm64-apple-darwin) |
| Core Lean 4 (`lean-core`) | `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| Mathlib Profile (`lean-mathlib`) | `leanprover/lean4:v4.35.0-rc2` (prebuilt Mathlib commit `06535612`) |
| Python | `Python 3.14.2` (standard library only for deterministic compiler) |
| LaTeX | TeX Live 2026 (`pdflatex`, `xelatex`, `lualatex`) |
| Hardware Telemetry (`astop`) | Verified healthy standalone daemon (`127.0.0.1:9723`) |

## 2. Actual Execution Results (Zero Fabricated Runs)

| Verification Gate | Command | Exact Result |
|-------------------|---------|--------------|
| **Lean 4 Library Build** | `lake build Morphed` | **PASS** — `34/34` build jobs across all `16` Lean modules, `0` errors, `0` warnings |
| **Lean Axiom Audit** | `#print axioms` on Round 4 (27 decls) & Round 5 (23 decls) + Round 1–3 suites | **PASS** — Zero `sorry`, zero `admit`, zero `sorryAx`, zero custom axioms |
| **Complete Unit & Adversarial Test Suite** | `python3 -m unittest discover -s tests -p 'test_*.py' -v` | **PASS** — **`80/80 OK` in `97.16 s`** (55 Round 1–4 + 6 Round 5 reverse + 19 Round 5 adversarial) |
| **Examples A–F End-to-End** | `./morph verify` / `parse` / `decompile` / `roundtrip` / `document` / `audit-exposition` / `sync` | **PASS** — All 6 examples succeeded (`PROVED`, `ROUND_TRIP_VERIFIED`, `valid_manifest: true`, `classification: UNCHANGED`) |
| **Generated LaTeX PDF Compilation** | `pdflatex -interaction=nonstopmode -halt-on-error` on `examples/project_exposition/project_exposition.tex` & `benchmarks/round5_artifacts/project_exposition.tex` | **PASS** — Both compiled cleanly to PDF with `0` LaTeX errors |
| **Internal Markdown Link Audit** | Automated scan of all root & `docs/*.md` links | **PASS** — `0` broken internal links |
| **Security & Hygiene Audit** | Automated scan of all non-ignored files | **PASS** — `0` secret hits, `0` large binaries (>500 KB), `0` machine-specific `/Users/` paths in public-facing docs, `0` unrelated repo copies |

## 3. Verified Round 5 Benchmark Denominators (`benchmarks/round5_benchmark_results.json`)
- **Declarations Targeted**: `104` across Tiers A–D (`30 + 30 + 20 + 24`)
- **Successfully Extracted**: `102/104` (`2` Tier B names `mul_zero`, `zero_mul` absent from imported submodule and honestly reported as `missing`)
- **Clean Kernel Axioms & Proof Terms Extracted**: `102/102` extracted declarations
- **Fully Decoded Semantic Statements**: `93/102 (91.2%)`
- **Partial Expositions (Explicit Opaque Terms Preserved)**: `9/102 (8.8%)` (`dist_comm`, `dist_triangle`, `dist_self`, `dist_nonneg`, `continuous_id`, and 4 MORPH metatheory theorems)
- **Lean-Kernel Round-Trip Verified**: `8/10` (`ROUND_TRIP_VERIFIED`); remaining `2/10` reached `EXPOSITION_SEMANTICALLY_CERTIFIED`
- **Level 4 vs Level 3 Compression**: Steps `341 → 189` (`-44.57%`), TeX bytes `156,607 → 125,292` (`-20.00%`), PRISM deterministic sufficiency `0.9979` before and after
- **Separated Optional Arm F (LLM `qwen3.5:9b`, 12 decls)**: `0/12` certified, omitted classical-axiom warning on `3/12` declarations (`4,447` tokens)

## 4. Known Remaining Limitations
See [limitations.md](limitations.md) and [OPEN_OBLIGATIONS.md](../OPEN_OBLIGATIONS.md): minimal Python surface-lexing TCB, unmodeled Mathlib constants (`opaque`), elaboration non-injectivity (`forward_non_injective_info_loss`), conserved intrinsic mathematical cost (`complexity_transfer_lower_bound`), and absence of human-subject evaluation.
