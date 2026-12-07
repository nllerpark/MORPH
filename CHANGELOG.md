# Changelog

All notable research and engineering milestones of MORPH are documented in this file.
Versioning tracks private research milestones and does not imply production readiness or complete mathematical coverage.

## [v0.5.0] — 2026-12-07 (Round 5: Certified Proof Decompilation, Bidirectional Semantics & Consolidation)

### Added
- **Lean 4 Bidirectional Metatheory (5 new modules; 16 total, 34 build jobs, 23 new verified declarations, zero `sorry`/custom axioms)**:
  - `src/lean/MorphReverseSemantics.lean`: Partial reverse decoder `D_Lean`, **Theorem A** (`reverse_statement_soundness`), **Theorem D** (`forward_reverse_semantic_stability`), and opaque/`Nat.sub` safety.
  - `src/lean/MorphProofDecompilation.lean`: Curry–Howard scoped proof-term decompiler, **Theorem B** (`proof_decompilation_soundness`), **Theorem G** (`decompile_scope_preservation`), **Theorem H** (`compositional_decompilation`).
  - `src/lean/MorphSemanticGeneration.lean`: Non-circular controlled discourse generation soundness (**Theorem C**) and one-to-many realization (`discourse_non_uniqueness`).
  - `src/lean/MorphExpositionCompression.lean`: Unused-step elimination (**Theorem F1**), equality-chain compression (**Theorem F2**), and vector human-cost tradeoff (`shortest_not_clearest_tradeoff`).
  - `src/lean/MorphBidirectional.lean`: **Theorem E** (`reverse_forward_verification`), semantic quotient retraction (`quotient_roundtrip_id`), non-injectivity information-loss impossibility (`forward_non_injective_info_loss`), and PRISM deterministic exposition sufficiency.
- **Deterministic LLM-Independent Reverse Compiler (`src/morph/reverse/`)**:
  - Direct `Lean.Environment` / `ConstantInfo` / `Lean.Expr` / `Lean.collectAxioms` extraction for human-written `.lean` files, prebuilt Mathlib `.olean` modules, and project modules.
  - Reverse mathematical semantics (`expression_decoder.py`), Curry–Howard proof-term decompiler (`proof_term_decoder.py`), tactic-certificate reconstruction (`certificate_decoder.py`), 12-state verification status lattice (`status.py`), and `MorphReverseCompiler` (`reverse_pipeline.py`).
- **Reverse Linguistics & Exposition Stack (`src/morph/linguistics/`, `src/morph/exposition/`)**:
  - Reverse Lambek/Montague/DRT realization (`semantic_generation.py`, `discourse_generation.py`), certified exposition compression (`proof_compression.py`), PRISM exposition audit & human vector complexity (`exposition_metrics.py`), Levels 1–6 TeX & Markdown backends (`tex_emitter.py`, `markdown_emitter.py`, `document_builder.py`), and synchronization/stale-document change classifier (`synchronization.py`).
- **CLI Commands**: `morph decompile`, `morph document`, `morph roundtrip`, `morph audit-exposition`, `morph sync`.
- **Verification, Benchmarks & Consolidation**:
  - 25 new Round 5 tests (`test_round5_reverse_compiler.py` + 19-category `test_round5_adversarial.py`), bringing total regression suite to **80/80**.
  - 104-declaration 4-tier benchmark (`benchmarks/round5_benchmark.py`) with 102/104 extracted, 93/102 fully decoded, 9/102 partial opaque, 8/10 true Lean-kernel round-trip verified, and -44.57% step / -20.00% TeX-byte compression at 0.9979 PRISM sufficiency.
  - Consolidated documentation hierarchy, runnable Examples A–F, security/hygiene audit, and release verification manifest.

## [v0.4.0] — Round 4: Mathematical Linguistics, Information Theory & Representation Complexity
- Added 4 Lean 4 modules (`MorphLambek.lean`, `MorphDiscourse.lean`, `MorphInformation.lean`, `MorphRepComplexity.lean`; 27 verified declarations).
- Implemented noncommutative CKY Lambek chart parser, Montague compositional semantics & scope-ambiguity enumerator, multi-paragraph DRT anaphora engine, attribute grammar (partial vs totalized division), De Bruijn tree transducers, common subproof DAG sharing, context-pressure-aware scoped scheduling, and compact canonical prompt spec (-70.24% static tokens).
- Ran 7-arm × 20-fresh-held-out-theorem × 2-model experiment (280 trials) and deterministic causal ablations.

## [v0.3.0] — Round 3: Certified Translation Validation & Scoped Scheduling Invariance
- Added `MorphCertValidator.lean` (`validateStmtCert_sound`, non-circular independent source/target semantics) and `MorphScheduling.lean` (`scoped_block_scheduling_invariance`).
- Added certificate-producing emitter + independent `P_oracle ↔ Q_emitted` oracle, 10/10 research-level Mathlib benchmarks (`R1–R10`), 12/12 adversarial mutation detection, and 40-theorem × 3-arm × 2-model controlled experiment.

## [v0.2.0] — Round 2: Mathlib Integration & Model-Independent Formalization
- Added dual `lean-core` / `lean-mathlib` profiles reusing prebuilt local Mathlib, live environment-backed theorem linker, independent elaborated-type audit, 20/20 Mathlib benchmarks (`A–O` + `H1–H5`), and initial local-LLM blind benchmark.

## [v0.1.0] — Round 1: Initial Multi-Frontend Forward Proof Compiler
- Built Python, TeX, and controlled discourse frontends, unified AST, SSA-style Typed Proof IR, scoped dependency scheduler, Lean 4 emitter/verifier, bounded local repair, CLI (`./morph`), 12/12 core benchmarks (`A–L`), 7/7 negative rejection cases (`N1–N7`), and initial Lean metatheory (`Morphed`, `SemanticIntegrity`, `RepresentationBoundary`, `MorphRuntime`, `MorphMetatheory`).
