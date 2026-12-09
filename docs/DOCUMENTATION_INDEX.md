# MORPH Documentation Index

This index organizes MORPH's documentation across six clearly separated categories while preserving all historical Round 1–5 research reports in their original paths for manifest and link integrity.

---

## 1. User Documentation
- [README.md](../README.md) — Project overview, bidirectional architecture, quick start, experimental summary, and limitations
- [LICENSE_RATIONALE.md](LICENSE_RATIONALE.md) — Author's rationale for the BSD 3-Clause license: unrestricted reuse, composition, and extension in mathematical software
- [installation.md](installation.md) — Reproducible installation, Lean/Mathlib profile setup, and optional Ollama configuration
- [quickstart.md](quickstart.md) — Walkthrough of verified runnable Examples A–F (`examples/`)
- [MORPH_SOURCE_SPEC.md](MORPH_SOURCE_SPEC.md) — Full MORPH Python & Discourse source language reference
- [MORPH_SOURCE_SPEC_COMPACT.md](MORPH_SOURCE_SPEC_COMPACT.md) — MDL-compressed compact prompt specification (-70.24% static tokens)
- [cli_reference.md](cli_reference.md) — Complete reference for every implemented `./morph` CLI command

## 2. Developer & Architecture Documentation
- [COMPILER_ARCHITECTURE.md](COMPILER_ARCHITECTURE.md) — End-to-end Round 1–5 forward and reverse compiler architecture
- [ROUND5_REVERSE_COMPILER_ARCHITECTURE.md](ROUND5_REVERSE_COMPILER_ARCHITECTURE.md) — Reverse compilation & exposition pipeline
- [ROUND5_LEAN_ENVIRONMENT_EXTRACTION.md](ROUND5_LEAN_ENVIRONMENT_EXTRACTION.md) — Live `Lean.Environment` / `Lean.Expr` extraction
- [ROUND4_COMPILER_IMPLEMENTATION.md](ROUND4_COMPILER_IMPLEMENTATION.md) — Round 4 linguistics, attribute, compression & scheduling modules
- [verification_model.md](verification_model.md) — Forward 5-stage trust boundary, reverse 12-state status lattice, and remaining TCB
- [reproducibility.md](reproducibility.md) — Exact commands to reproduce Lean builds, tests, benchmarks, and TeX artifacts

## 3. Mathematical Theory & Machine-Checked Metatheory
- [THEOREM_INVENTORY.md](THEOREM_INVENTORY.md) — Navigable inventory of all 19 Lean 4 metatheory modules, axioms, and implementation correspondence
- [AXIOM_AUDIT.md](AXIOM_AUDIT.md) — Repo-wide per-declaration transitive axiom audit table (142 declarations; regenerate via `benchmarks/scripts/audit_axioms.py`)
- [MATHEMATICAL_FOUNDATIONS.md](MATHEMATICAL_FOUNDATIONS.md) — Unified formal foundations across Rounds 1–8, incl. the integrated mathematical-compiler framework map
- [PROOF_LEDGER.md](../PROOF_LEDGER.md) — Chronological ledger of all verified Lean theorems and benchmark proofs
- [ROUND6_BIDIRECTIONAL_THEOREMS.md](ROUND6_BIDIRECTIONAL_THEOREMS.md) — Round 6 properties A–F mapping + `MorphJustification` J1–J3 (emitted-chain soundness, premise discharge, fragment-gate necessity)
- [ROUND5_BIDIRECTIONAL_THEOREMS.md](ROUND5_BIDIRECTIONAL_THEOREMS.md) — Bidirectional Theorems A–H and quotient retraction
- [ROUND5_COMPLETE_THEOREMS.md](ROUND5_COMPLETE_THEOREMS.md) — Round 5 23-declaration theorem ledger
- [ROUND5_COUNTEREXAMPLES.md](ROUND5_COUNTEREXAMPLES.md) — Round 5 formal & empirical counterexamples
- [ROUND4_COMPLETE_THEOREMS.md](ROUND4_COMPLETE_THEOREMS.md) — Round 4 27-declaration theorem ledger
- [ROUND4_COUNTEREXAMPLES.md](ROUND4_COUNTEREXAMPLES.md) — Round 4 formal & empirical counterexamples

## 4. Experimental, Benchmark & Audit Reports
- [SMALL_MODEL_RESULTS.md](SMALL_MODEL_RESULTS.md) — **AUTO-GENERATED** small-model benchmark results (regenerate: `python3 benchmarks/scripts/report_benchmarks.py`)
- [BENCHMARK_HISTORY.md](BENCHMARK_HISTORY.md) — Round 1–7 benchmark history, exact arm definitions, comparability ledger
- [BENCHMARK_METHODOLOGY.md](BENCHMARK_METHODOLOGY.md) — Suite/arms/fairness/certification methodology (binding rules: `benchmarks/protocol.md`)
- [MODEL_PROVENANCE.md](MODEL_PROVENANCE.md) — Model digests, quantizations, contexts, backends, sampling records; missing ranges & restoration
- [experimental_results.md](experimental_results.md) — Consolidated Round 2–5 experimental record, controls, and caveats
- [RELEASE_VERIFICATION.md](RELEASE_VERIFICATION.md) — Round 5 `v0.5.0` release verification record & checksums
- [RELEASE_PREVIEW.md](RELEASE_PREVIEW.md) — `v0.6.0` public research preview: positioning, GitHub metadata, publication receipt, AI-assistance disclosure
- [DEVELOPMENT_MODEL_PROVENANCE.md](DEVELOPMENT_MODEL_PROVENANCE.md) — Local-LLM development provenance (development vs benchmark models, no self-improvement claim)
- [REPOSITORY_AUDIT.md](REPOSITORY_AUDIT.md) — Repository hygiene, link, and security/privacy audit
- [ROUND6_BASELINE_AUDIT.md](ROUND6_BASELINE_AUDIT.md) — Round 6 repository-state recovery & defect reproduction audit
- [ROUND6_TRUST_BOUNDARY.md](ROUND6_TRUST_BOUNDARY.md) — Per-boundary trust map (verified / validated / tested / trusted / unsupported)
- [ROUND6_COMPILER_IMPROVEMENTS.md](ROUND6_COMPILER_IMPROVEMENTS.md) — Round 6 reverse & forward compiler change inventory
- [ROUND6_VERIFICATION.md](ROUND6_VERIFICATION.md) — Round 6 verification receipts (89/89 tests, 36 jobs, 10/10 round-trips)
- [ROUND6_LOCAL_MODEL_EXPERIMENT.md](ROUND6_LOCAL_MODEL_EXPERIMENT.md) — Local-model self-hosting pilot (`qwen4:35b-a3b-nvfp4`, N=10, 5 arms)
- [ROUND6_COUNTEREXAMPLES.md](ROUND6_COUNTEREXAMPLES.md) — Round 6 kernel-checked & reproduced counterexamples
- [ROUND8_CERTIFICATE_RECONSTRUCTION.md](ROUND8_CERTIFICATE_RECONSTRUCTION.md) — Round 8 M1: arithmetic certificate reconstruction (OB-R6-01 discharged; 112/112 tests, 38 jobs, 10/10 round-trips)
- [ROUND8_STRUCTURED_DISCOURSE.md](ROUND8_STRUCTURED_DISCOURSE.md) — Round 8 M2: structured case analysis & induction (OB-R6-02 discharged; 136/136 tests; struct_04/06/07 kernel round-trips)
- [ROUND8_NONSCALAR_CERTIFICATION.md](ROUND8_NONSCALAR_CERTIFICATION.md) — Round 8 M3: certified exact 2×2 matrix fragment (OB-R4-02 advanced; 158/158 tests; 19 modules/40 jobs; kernel adversarial controls)
- [ROUND8_MATHLIB_SEMANTIC_LINKER.md](ROUND8_MATHLIB_SEMANTIC_LINKER.md) — Round 8 M4: environment-backed Mathlib semantic linker (OB-R6-03 discharged; 172/172 tests; 504,733-theorem version-keyed index; measured costs)
- [ROUND8_TEX_PROOF_FRONTEND.md](ROUND8_TEX_PROOF_FRONTEND.md) — Round 8 M5a: TeX proof-environment frontend (two proof shapes, line-preserving discourse lowering, statement-integrity gates, 54 tests; fragment-level certification via FrontendTransducerCertificate)
- [ROUND5_EXPERIMENTAL_RESULTS.md](ROUND5_EXPERIMENTAL_RESULTS.md) — 104-declaration 6-arm reverse benchmark
- [ROUND5_ABLATION_REPORT.md](ROUND5_ABLATION_REPORT.md) — Round 5 exposition compression & component ablations
- [ROUND5_ADVERSARIAL_AUDIT.md](ROUND5_ADVERSARIAL_AUDIT.md) — 19/19 reverse-compilation adversarial mutation audit
- [ROUND4_EXPERIMENTAL_RESULTS.md](ROUND4_EXPERIMENTAL_RESULTS.md) — 7-arm × 20-held-out-theorem × 2-model experiment
- [ROUND4_ABLATION_REPORT.md](ROUND4_ABLATION_REPORT.md) — Round 4 causal compiler & LLM ablations

## 5. Historical Research Records (Preserved Verbatim)
- **Foundations & Rounds 1–3**: [ROUND1_AUDIT.md](ROUND1_AUDIT.md), [SEMANTIC_INTEGRITY.md](SEMANTIC_INTEGRITY.md), [REPRESENTATION_BOUNDARY_INTEGRITY.md](REPRESENTATION_BOUNDARY_INTEGRITY.md), [DEFINITION_SOUNDNESS.md](DEFINITION_SOUNDNESS.md), [DYNAMIC_SUFFICIENCY.md](DYNAMIC_SUFFICIENCY.md), [QUANTITATIVE_INFORMATION_LOSS.md](QUANTITATIVE_INFORMATION_LOSS.md), [SPECIFICATION_UNDERDETERMINATION.md](SPECIFICATION_UNDERDETERMINATION.md), [MUTATION_BENCHMARK.md](MUTATION_BENCHMARK.md), [NOVELTY_AUDIT.md](NOVELTY_AUDIT.md)
- **Round 4 Technical Reports (19 files)**: [ROUND4_MATHEMATICAL_LINGUISTICS.md](ROUND4_MATHEMATICAL_LINGUISTICS.md), [ROUND4_LAMBEK_CALCULUS.md](ROUND4_LAMBEK_CALCULUS.md), [ROUND4_COMPOSITIONAL_SEMANTICS.md](ROUND4_COMPOSITIONAL_SEMANTICS.md), [ROUND4_DISCOURSE_REPRESENTATION.md](ROUND4_DISCOURSE_REPRESENTATION.md), [ROUND4_ATTRIBUTE_GRAMMAR.md](ROUND4_ATTRIBUTE_GRAMMAR.md), [ROUND4_CERTIFIED_TREE_TRANSFORMATIONS.md](ROUND4_CERTIFIED_TREE_TRANSFORMATIONS.md), [ROUND4_INFORMATION_THEORY.md](ROUND4_INFORMATION_THEORY.md), [ROUND4_PRISM_INTEGRATION.md](ROUND4_PRISM_INTEGRATION.md), [ROUND4_REPRESENTATION_COMPLEXITY.md](ROUND4_REPRESENTATION_COMPLEXITY.md), [ROUND4_PROOF_SCHEDULING_COMPLEXITY.md](ROUND4_PROOF_SCHEDULING_COMPLEXITY.md), [ROUND4_SEMANTIC_COMPRESSION.md](ROUND4_SEMANTIC_COMPRESSION.md), [ROUND4_CATEGORICAL_FOUNDATIONS.md](ROUND4_CATEGORICAL_FOUNDATIONS.md), [ROUND4_FINAL_VERDICT.md](ROUND4_FINAL_VERDICT.md)
- **Round 5 Technical Reports (24 files)**: [ROUND5_FROZEN_BASELINE.md](ROUND5_FROZEN_BASELINE.md), [ROUND5_REVERSE_MATHEMATICAL_SEMANTICS.md](ROUND5_REVERSE_MATHEMATICAL_SEMANTICS.md), [ROUND5_PROOF_TERM_DECOMPILATION.md](ROUND5_PROOF_TERM_DECOMPILATION.md), [ROUND5_TACTIC_CERTIFICATE_RECONSTRUCTION.md](ROUND5_TACTIC_CERTIFICATE_RECONSTRUCTION.md), [ROUND5_MATHEMATICAL_LANGUAGE_GENERATION.md](ROUND5_MATHEMATICAL_LANGUAGE_GENERATION.md), [ROUND5_DISCOURSE_GENERATION.md](ROUND5_DISCOURSE_GENERATION.md), [ROUND5_TEX_GENERATION.md](ROUND5_TEX_GENERATION.md), [ROUND5_PRISM_EXPOSITION_THEORY.md](ROUND5_PRISM_EXPOSITION_THEORY.md), [ROUND5_HUMAN_REPRESENTATION_COMPLEXITY.md](ROUND5_HUMAN_REPRESENTATION_COMPLEXITY.md), [ROUND5_CERTIFIED_PROOF_COMPRESSION.md](ROUND5_CERTIFIED_PROOF_COMPRESSION.md), [ROUND5_INFORMATION_LOSS_AND_LIMITATIONS.md](ROUND5_INFORMATION_LOSS_AND_LIMITATIONS.md), [ROUND5_PROJECT_DOCUMENT_GENERATION.md](ROUND5_PROJECT_DOCUMENT_GENERATION.md), [ROUND5_SEMANTIC_SYNCHRONIZATION.md](ROUND5_SEMANTIC_SYNCHRONIZATION.md), [ROUND5_REPRODUCIBILITY.md](ROUND5_REPRODUCIBILITY.md), [ROUND5_FINAL_VERDICT.md](ROUND5_FINAL_VERDICT.md)
- **Chronological Log**: [PROGRESS.md](../PROGRESS.md), [CHANGELOG.md](../CHANGELOG.md)

## 6. Open Obligations & Limitations
- [limitations.md](limitations.md) — Consolidated limitations and scope boundaries
- [OPEN_OBLIGATIONS.md](../OPEN_OBLIGATIONS.md) — Master open obligation tracker
- [ROUND4_REMAINING_OBLIGATIONS.md](ROUND4_REMAINING_OBLIGATIONS.md), [ROUND5_REMAINING_OBLIGATIONS.md](ROUND5_REMAINING_OBLIGATIONS.md), [ROUND6_REMAINING_OBLIGATIONS.md](ROUND6_REMAINING_OBLIGATIONS.md)
- [ROUND6_FINAL_VERDICT.md](ROUND6_FINAL_VERDICT.md) — Round 6 final verdict (verified improvements, discharged obligations, honest limitations)
