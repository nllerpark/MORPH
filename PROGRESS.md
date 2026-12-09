# MORPH Progress Log

This document records the milestones achieved during the development of the
MORPH compiler, its Semantic Integrity Layer, and Implementation Round 1.

## Prior Milestones (Preserved Baseline)

* **Environment inspection** – Verified Python 3.14.2, Lean 4.36.0, Lake 5.0.0.
* **Minimal language** – Defined `Expr`, `Ty`, typing rules, and evaluator in
  `src/lean/Morphed.lean`.
* **Identity translation** – Implemented a Python‑to‑Lean translator (`src/morph_translator.py`)
  that emits Lean code using the `Expr` datatype.
* **Semantic Integrity Layer** – Added fingerprint embedding, verification, and
  regression tests (`src/semantic_integrity.py`, `tests/test_semantic_integrity.py`).
* **Lean library configuration** – Fixed `lakefile.lean` and added `SemanticIntegrity`
  to the library roots.
* **Documentation** – Created introductory docs for semantic integrity, definition
  soundness, underdetermination, mutation benchmark, quantitative information loss,
  and dynamic sufficiency.
* **SemanticIntegrity fix** – Fixed pattern matching in `SemanticIntegrity.lean`
  by using dot-prefixed constructors (`.var`, `.add`, …).

## Implementation Round 1 — Multi-Frontend Mathematical Proof Compiler

* **Repository Audit** – Recorded baseline state (branch `main`, no prior commits,
  all existing files preserved untouched except syntax repair in `RepresentationBoundary.lean`
  and root registration in `lakefile.lean`). Verified Lean 4.36.0 + `Std` environment
  (`packages: []` in `lake-manifest.json`).
* **Lean Runtime & Formal Metatheory (`src/lean/`)**:
  * Repaired comment/bind syntax in `src/lean/RepresentationBoundary.lean` and verified
    `representation_boundary_integrity` under `lake build Morphed` (axioms: `[propext]`).
  * Added zero-axiom `src/lean/MorphRuntime.lean` with linearly ordered field lemmas
    (`sq_nonneg`, `mul_nonneg_of_nonneg`, `am_gm_two`, `four_mul_le_add_sq`, `div_pos_of_pos`,
    non-vacuity witness `ordered_field_nonvacuous`), finite sums (`finSumNat`, `gauss_sum_nat`),
    exact 2×2 matrices (`Mat2.det_mul`, `Mat2.trace_add`, `Mat2.trace_mul_comm`), and exact
    computational certificate helpers.
  * Added `src/lean/MorphMetatheory.lean` proving full progress & type preservation for
    `Morphed.Expr` (`morphed_type_soundness`), SSA proof block soundness (`validBlock_sound`),
    scoped case-split soundness (`scoped_case_split_sound`), scope weakening (`scope_weakening`),
    independent-step scheduling soundness (`independent_swap_sound`), frontend independence
    (`frontend_independence`), and statement preservation (`statement_preservation`) — all
    zero `sorry`, zero custom axioms.
* **Multi-Frontend Compiler Architecture (`src/morph/`)**:
  * Implemented unified AST & mathematical type system (`types.py`, `ast_nodes.py`, `diagnostics.py`).
  * Implemented MLIR-inspired SSA Typed Proof IR with lexical scopes (`ir.py`).
  * Implemented three frontends: safe AST-only mathematical Python (`python_frontend.py`),
    strict disambiguating mathematical TeX (`tex_frontend.py`), and Controlled Mathematical
    Discourse (`discourse_frontend.py`).
  * Implemented lowering, bidirectional typechecker with division-obligation detection and
    goal classification, scoped dependency graph with cycle detection & topological scheduling,
    alpha-canonical statement preservation checker, and environment-aware theorem registry.
  * Implemented scope-aware Lean 4 emitter with line-level `SourceMap`, actual Lean 4 compiler
    verification driver (`lake env lean`), `#print axioms` & forbidden-token auditor,
    source-mapped mathematical diagnostic translator, and bounded local IR node repair.
  * Implemented model-independent local LLM JSON protocol (`protocol.py`) and full CLI
    (`./morph parse|lower|compile|verify|explain|protocol`).
* **End-to-End Benchmarks & Verification**:
  * Verified **12/12 positive benchmarks (A–L)** against the actual Lean 4.36.0 kernel
    with 100% statement preservation, 100% clean axiom audits, and 0 compiler warnings
    (artifacts in `benchmarks/generated/Bench_A.lean`–`Bench_L.lean` and `benchmark_report.json`).
  * Verified multi-frontend independence across Python, TeX, and Controlled Mathematical Discourse.
  * Verified **7/7 negative tests (N1–N7)** (false theorem, missing denominator assumption,
    invalid type, invalid branch scope, unsupported operation, ambiguous TeX, numerical
    loop masquerading as proof) are properly rejected or flagged `OPEN`/`TESTED`.
  * Verified all **13/13 automated tests** (`tests/test_morph_compiler.py` +
    `tests/test_semantic_integrity.py`).
* **Foundational & Architectural Docs** – Added `docs/MATHEMATICAL_FOUNDATIONS.md` and
  `docs/COMPILER_ARCHITECTURE.md`.

## Implementation Round 2 — Mathlib Linking, Semantic Audit, and Real-World Proof Compilation

* **Round 1 Freeze & Independent Audit**:
  * Froze SHA-256 checksums of all 69 Round 1 files in `research/state/ROUND1_BASELINE.json`.
  * Published independent theorem-by-theorem critique in `docs/ROUND1_AUDIT.md`, explicitly
    documenting that `MorphMetatheory.lean` models a separate abstract integer fragment and
    does **not** establish mechanized correspondence with the executable Python compiler.
* **Dual Backend Profiles (`src/morph/env_config.py`)**:
  * Preserved standalone `lean-core` (`leanprover/lean4:v4.36.0`, `Init`/`Std`/`MorphRuntime`).
  * Added `lean-mathlib` reusing local prebuilt Mathlib `06535612` (`leanprover/lean4:v4.35.0-rc2`
    at `/Users/ada/opt/finer/lean`) read-only with zero downloads or rebuilds.
* **Environment-Backed Theorem Linker (`src/morph/passes/linker.py`)**:
  * Implemented live `Lean.Meta` / `Lean.Environment` declaration lookup, signature/typeclass
    extraction, candidate ranking, live Lean applicability verification, and disk caching
    (`.morph_cache/linker_cache.json`). Successfully discovered Mathlib `06535612` API updates
    (`Submodule.starProjection`, `Mathlib.Basic.Complex.Basic`, `abs_real_inner_le_norm`,
    `Matrix.det_mul`, `ContinuousLinearMap.opNorm_comp_le`, `MeasureTheory.measure_mono`).
* **Adversarial Semantic Audit, Extended IR, & 5-Stage Security Trust Boundary**:
  * Added `src/morph/security.py` blocking raw Lean injection (`sorry`, `admit`, `axiom`, `:= by`,
    `#eval`, `unsafe`) and path traversal.
  * Added `src/morph/passes/semantic_audit.py` catching `Nat` truncating subtraction, `Int`
    truncating division, variable shadowing/capture, vacuous/inconsistent assumptions, quantifier
    and strict/non-strict flips, plus independent inspection of Lean's actual `#check @<thm>`
    elaborated theorem type.
  * Extended `ProofIR` with `TypeclassConstraint`, scoped `MetaVar`, `implicit_deps`, `metavar_deps`,
    dependent matrix dimensions, and higher-order lambdas/applications; upgraded `dependency.py`
    scheduler to respect implicit & metavariable dependencies.
  * Separated 5 independent trust stages (`SOURCE_VALIDATED`, `IR_VALIDATED`, `TARGET_ELABORATED`,
    `KERNEL_VERIFIED`, `SEMANTICALLY_CERTIFIED`).
* **Advanced Mathlib Benchmarks A–O + Held-Out H1–H5 (`benchmarks/mathlib_suite.py`)**:
  * Verified **20/20** Mathlib benchmarks (**15/15 categories A–O** + **5/5 held-out structural
    variations H1–H5**) reaching `PROVED` and `SEMANTICALLY_CERTIFIED` against live Mathlib `06535612`,
    with minimal auto-selected imports and zero hardcoded per-benchmark Lean output.
* **Local LLM Blind Benchmark (`benchmarks/llm_blind_benchmark.py`, `docs/MORPH_SOURCE_SPEC.md`)**:
  * Ran a live blind head-to-head benchmark using local Ollama `llama3.1:8b` across 8 theorems
    (strict automated leak-guard ensuring zero Lean syntax, tactic names, or Mathlib names in
    MORPH prompts; `astop` telemetry recorded before/after):
    * **MORPH (blind, zero Lean knowledge)**: **1/8 first-pass**, **4/8 (50%) verified &
      `SEMANTICALLY_CERTIFIED` after <= 2 mathematical repair rounds**, **37.1s** total runtime,
      **1,719** completion tokens.
    * **Direct Lean 4 (same `llama3.1:8b`, same 8 theorems, full Mathlib)**: **0/8 (0%)
      first-pass**, **0/8 (0%) after <= 2 repair rounds**, **126.6s** total runtime, **1,909**
      completion tokens.
  * Full raw results recorded in `benchmarks/llm_blind_results.json`.

## Implementation Round 3 — Certified Translation Validation, Scoped Scheduling Invariance, and Controlled Multi-Model Experiment

* **Lean-Verified Translation Certificate Validator (`src/lean/MorphCertValidator.lean`)**:
  * Defined independent `SourceExpr`/`SourceProp` and `TargetExpr`/`TargetProp` denotational
    semantics over exact rationals with domain predicates (`Nat`/`Int`/`Rat`), binder-capture
    checking (`noBinderCapture`), executable validator `validateStmtCert`, and machine-checked
    non-circular soundness theorem `Morph.Cert.validateStmtCert_sound` (zero `sorry`, zero
    custom axioms).
* **Global Scoped Proof Scheduling Invariance (`src/lean/MorphScheduling.lean`)**:
  * Modeled unified explicit + implicit + metavariable dependencies and lexical `ScopedBlock`
    regions (`flat`, `caseSplit`, `induction`) without flattening dependent scopes.
  * Proved `exists_admissible_schedule`, `adjacent_swap_preserves_admissible`,
    `connected_by_independent_swaps`, `valid_under_admissible_schedule`,
    `global_scheduling_invariance`, and `scoped_block_scheduling_invariance` (zero `sorry`,
    zero custom axioms).
* **Certificate-Producing Pipeline & Independent `P ↔ Q` Oracle**:
  * Added `src/morph/passes/cert_builder.py` and `src/morph/passes/independent_oracle.py`.
  * Compiled theorems now emit kernel-checked `_cert_valid := by decide`,
    `_sem_equiv := Morph.Cert.validateStmtCert_sound ...`, and `_stmt_iff : P_oracle ↔ Q_emitted`.
* **Source Ergonomics Upgrade**:
  * Added Pythonic quantifier generators (`all(... for x in T)`, `any(... for y in T)`),
    Curry-Howard proof-handle returns (`return h`, `return h1 and h2`), and `if cond: ... return ...`
    implication syntax in `src/morph/frontends/python_frontend.py` and `docs/MORPH_SOURCE_SPEC.md`.
* **Research-Level Mathlib Benchmarks (`benchmarks/research_math_suite.py`)**:
  * Verified **10/10** research-level theorems (`R1–R10`: Hilbert-space parallelogram law,
    orthogonal projection decomposition, operator norm triangle inequality, PSD Gram matrix
    `Matrix.PosSemidef (Aᴴ * A)`, 2×2 Schur complement positivity, determinant of transpose-product,
    reverse triangle inequality, exact rational certificate, scaled-sum sequence convergence,
    and modular power congruence) — all `PROVED` and `SEMANTICALLY_CERTIFIED`.
* **12-Category Adversarial Mutation Suite (`tests/test_round3_adversarial.py`)**:
  * Verified **12/12 (100% detection coverage)** across quantifier reversal, binder capture
    (both compiler and Lean `MorphCertValidator`), altered constants, strict/non-strict swap,
    hidden hypotheses, type substitution, incorrect coercions, inconsistent assumptions, false
    theorem references, dependency omission, invalid scheduling (both compiler and Lean
    `MorphScheduling.Admissible`), and corrupted translation certificates rejected by Lean `decide`.
* **Controlled 40-Theorem × 3-Arm × 2-Model Blind Experiment (`benchmarks/controlled_experiment.py`)**:
  * Ran 240 paired trials across `llama3.1:8b` and `qwen3.5:9b` (`think: false`, `N=40` randomized
    theorems with 15 held-out, `temperature=0.1`, `seed=42`, `max_repairs=1`, `astop` telemetry):
    * **`llama3.1:8b`**: Arm A (Direct Lean) `1/40` (2.5%), **Arm B (MORPH Blind) `14/40` (35.0%, 95% CI `[22.1%, 50.5%]`, 14/14 kernel-certified)**, Arm C (Assisted Lean) `6/40` (15.0%); McNemar B vs A $p = 0.000977$, B vs C $p = 0.0574$.
    * **`qwen3.5:9b`**: Arm A (Direct Lean) `5/40` (12.5%), **Arm B (MORPH Blind) `26/40` (65.0%, 95% CI `[49.5%, 77.9%]`, 26/26 kernel-certified)**, Arm C (Assisted Lean) `3/40` (7.5%); McNemar B vs A $p = 4.9\times 10^{-5}$, B vs C $p < 10^{-6}$.
  * Full raw metrics recorded in `benchmarks/controlled_experiment_results.json`.



## Implementation Round 4 — Mathematical Linguistics, Information Theory, and Certified Semantic Compilation

* **Round 3 Baseline Frozen (`research/state/ROUND3_BASELINE.json`)**:
  * Recorded SHA-256 checksums for all 120 Round 3 files; preserved all Round 1–3 code, tests, and benchmarks intact.
* **4 New Machine-Checked Lean 4 Metatheory Modules (11 Modules Total, 24 Build Jobs, 0 Errors/Warnings, 27 New Verified Declarations, Zero `sorry`/Custom Axioms)**:
  * `src/lean/MorphLambek.lean`: Noncommutative Lambek calculus (`LambekSeq`), Montague compositionality (`compositionality_rdiv`, `compositionality_ldiv`), exact residuation (`left_residuation`, `right_residuation`), counterexample (`grammatical_not_logically_valid`), semantic category laws (`sem_id_comp`, `sem_comp_id`, `sem_comp_assoc`, `compile_preserves_id`).
  * `src/lean/MorphDiscourse.lean`: Structured DRS `D = (U, C, H, B, E, O)` (`introEntity_preserves_wf`, `introAssumption_preserves_wf`, `deriveEstablished_preserves_wf`, `discharged_hyp_inaccessible`), partial-division attribute soundness (`attr_div_sound`), binding-aware De Bruijn tree transducers (`transduceExpr_preserves_denotation`, `transduceProp_preserves_denotation`).
  * `src/lean/MorphInformation.lean`: Zero Bayes-risk loss (`det_preservation_implies_zero_risk_loss`), sufficiency counterexample (`sufficiency_not_logical_validity`), constructive pigeonhole & zero-distortion compression bound (`fin_pigeonhole`, `zero_distortion_cardinality_bound`), MDL amortized dominance & overhead counterexample (`mdl_amortized_dominance`, `mdl_overhead_counterexample`).
  * `src/lean/MorphRepComplexity.lean`: Vector proof complexity `(mathCost, adminCost)` Theorems A–F (`certified_representation_transfer`, `admin_transfer_and_separation`, `complexity_transfer_lower_bound`), peak-live-context scheduling reduction (`context_pressure_scheduling_reduction`), and common subproof sharing soundness (`dag_sharing_sound`).
* **Round 4 Compiler Packages & Passes**:
  * `src/morph/linguistics/{lambek_grammar,compositional_semantics,discourse_context}.py`
  * `src/morph/semantics/{attribute_constraints,tree_transducer}.py`
  * `src/morph/information/{metrics,semantic_compression}.py` + `docs/MORPH_SOURCE_SPEC_COMPACT.md` (-70.24% static spec size)
  * `src/morph/passes/context_pressure_scheduling.py`
  * Integrated into `MorphCompiler` (`src/morph/pipeline.py`) with causal ablation toggles.
* **Round 4 Test Suites (`tests/test_round4_linguistics.py`, `tests/test_round4_compression_scheduling.py`)**:
  * **16/16** tests passing across all 12 targeted linguistic families, attribute constraints, De Bruijn transducers, DAG sharing, context-pressure scheduling, and vector complexity.
* **Deterministic Causal Ablations (`benchmarks/round4_ablation.py`, `benchmarks/round4_ablation_results.json`)**:
  * Lambek+DRT discourse **6/6 (100%) vs 0/6 (0%)** legacy Round 1 discourse; DAG sharing **-40% to -50% IR nodes**; context-pressure scheduling **-14.3% to -20.0% avg live context** (admissibility preserved, Lean-verified); attribute constraints **3/3 vs 2/3** (catching unguarded partial division).
* **Controlled 7-Arm Held-Out Experiment (`benchmarks/round4_experiment.py`, `benchmarks/round4_experiment_results.json`, 20 Fresh Held-Out Theorems × 2 Models = 280 Trials, `astop` Telemetry Recorded)**:
  * **`qwen3.5:9b`**: Arm A (Direct Lean) `6/20`, Arm B (Assisted Lean w/ per-thm hint, uncertified) `15/20`, Arm C (MORPH R3 Full Spec) `9/20` (38,220 in tok), Arm D (MORPH R4 Compact Python) `6/20` (18,673 in tok, **-51.1%**), **Arm E (MORPH R4 Discourse Lambek+DRT) `12/20` (60%, 12/12 certified, 12,972 in tok, -66.1% vs C)**, Arm F (Unopt) `6/20`, Arm G (Uncertified diagnostic) `8/20` (**4/8 = 50% silent statement slips caught by certification!**).
  * **`llama3.1:8b`**: Arm A `2/20`, Arm B `10/20`, Arm C `5/20` (37,917 in tok), Arm D `3/20` (16,954 in tok, **-55.3%**), Arm E `3/20` (13,568 in tok, **-64.2%**), Arm F `3/20`, Arm G `3/20`.
* **19 Round 4 Technical Reports**: All 19 `docs/ROUND4_*.md` deliverables completed and cross-referenced.

## Implementation Round 5 — Certified Mathematical Proof Decompilation, Bidirectional Semantics, and Human-Readable Mathematics

* **Round 4 Baseline Frozen (`research/state/ROUND4_BASELINE.json`, `docs/ROUND5_FROZEN_BASELINE.md`)**:
  * Recorded SHA-256 checksums for all 163 Round 4 files; preserved all Round 1–4 code, Lean proofs, and tests intact.
* **5 New Machine-Checked Lean 4 Bidirectional Metatheory Modules (16 Modules Total, 34 Build Jobs, 0 Errors/Warnings, 23 New Verified Declarations, Zero `sorry`/Custom Axioms)**:
  * `src/lean/MorphReverseSemantics.lean`, `MorphProofDecompilation.lean`, `MorphSemanticGeneration.lean`, `MorphExpositionCompression.lean`, `MorphBidirectional.lean` — proving **Theorems A–H**, semantic quotient retraction (`quotient_roundtrip_id`), PRISM deterministic exposition sufficiency, and formal impossibility/tradeoff counterexamples.
* **Deterministic LLM-Independent Reverse Compiler & Exposition Stack**:
  * Real `Lean.Environment` / `Lean.Expr` / `ConstantInfo` / `Lean.collectAxioms` extractor (`src/morph/reverse/lean_environment.py`), reverse semantics (`expression_decoder.py`), Curry–Howard proof-term & tactic-certificate decompilers (`proof_term_decoder.py`, `certificate_decoder.py`), reverse Lambek/Montague/DRT generation (`semantic_generation.py`, `discourse_generation.py`), certified exposition compression (`proof_compression.py`), PRISM audit & human vector complexity (`exposition_metrics.py`), Levels 1–6 TeX & Markdown backends (`tex_emitter.py`, `markdown_emitter.py`, `document_builder.py`), and formal synchronization (`synchronization.py`).
  * CLI extended with `decompile`, `document`, `roundtrip`, `audit-exposition`, and `sync`.
* **Round 5 Tests & 19-Category Adversarial Suite**:
  * `tests/test_round5_reverse_compiler.py` (**6/6 PASS**, including real Mathlib `.olean` decompilation, true Lean-kernel round-trip, Level 6 dependency ordering, sync change classification, CLI).
  * `tests/test_round5_adversarial.py` (**19/19 = 100% detection** across all reverse-compilation mutation categories `RM01–RM19`).
* **104-Declaration 4-Tier Benchmark, 6-Arm Comparison & Ablations (`benchmarks/round5_benchmark.py`)**:
  * Extracted **102/104** real Lean/Mathlib declarations (102/102 clean axioms & proof terms), fully decoded **93/102 (91.2%)** with **9/102 (8.8%)** honestly preserved as `PARTIAL_EXPOSITION` opaque terms, achieved **8/10** full kernel `ROUND_TRIP_VERIFIED`, compressed Level 4 vs Level 3 steps by **-44.57%** (`341 → 189`) and TeX bytes by **-20.00%** with **0.0000** PRISM sufficiency loss (`0.9979`), and generated Level 6 project artifacts in `benchmarks/round5_artifacts/`.
  * Strictly separated optional Arm F (`qwen3.5:9b`, 12 theorems): **0/12 certified**, missed classical-axiom disclosure on **3/12** declarations (`4,447` tokens).
* **24 Round 5 Technical Reports**: All 24 `docs/ROUND5_*.md` deliverables completed and verified.

## Implementation Round 6 — Justification-Preserving Round-Trip, Trust-Boundary Closure, and Local-Model Self-Hosting Pilot

* **Baseline audit** (`docs/ROUND6_BASELINE_AUDIT.md`): Round 5 consolidation and
  private GitHub update confirmed complete (`origin/main` == local `main` @ `6f40590`,
  visibility PRIVATE); 80/80 baseline tests and clean incremental build re-verified;
  both OB-R5-02 round-trip failures reproduced exactly, plus three previously
  undocumented defects (vacuous-QED exposition, broken `field_simp; ring` sequencing,
  `lean-mathlib` profile-mixing `sorryAx` artifact path).
* **M1 — Justification-preserving round-trip (OB-R5-02 discharged, commit `f0ee844`)**:
  opaque tactic-certificate wrapper suppression with family-driven reconstruction;
  structural (not substring) AM-GM fragment gate; explicit `By theorem sq_nonneg(...) /
  Have / Since` discourse chains; vacuous-QED elimination with derivation notes and
  `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` ledger obligations; `Have` marker added to
  the Lambek grammar + rich re-parser (shared-grammar parity); live-environment-first
  theorem resolution under `lean-mathlib` (never emits `Morph.*` names into a Mathlib
  target); `field_simp <;> ring` sequencing repair; resolved-theorem import closure.
* **M2 — `MorphJustification.lean` metatheory (commit `cee7cc2`)**: 17th Lean module
  (36 build jobs, 0 errors/warnings): J1 `sos_chain_inference_preserving`
  (premise-driven chain soundness), J2 `chain_premises_kernel_discharged`
  (premises are `MorphRuntime` theorems), J3 `loose_fragment_not_inferential`
  (kernel-checked Int counterexample x=5,y=z=1 proving the structural gate
  necessary). Axioms: `[propext, Classical.choice, Quot.sound]`.
* **Round 6 verification**: full suite **89/89 OK** (9 new tests); true-round-trip
  re-run **10/10 verified** against the actual Lean 4 kernel
  (`benchmarks/round6_roundtrip_results.json`, astop-registered job
  `MORPH_R6_RTVERIFY`, exit 0); `elem_07`/`elem_11` now carry explicit
  justification chains.
* **Local-model self-hosting pilot** (`benchmarks/round6_local_model_pilot.py`):
  results recorded in `docs/ROUND6_LOCAL_MODEL_EXPERIMENT.md` and
  `benchmarks/round6_local_model_pilot_results.json`.

---

## Implementation Round 7 — Permanent Small-Model Benchmark Policy & Frozen Longitudinal Baseline

* **M0–M0d benchmark infrastructure** (`1527c98`, `cdd3647`, `90f5979`, `ce61932`):
  permanent reference models (`llama3.1:8b`, `qwen3.5:9b`, `qwen3.5:4b`);
  three-suite architecture (A frozen longitudinal / B expanding coverage /
  C independent held-out); six mandatory arms (A direct Lean, B assisted Lean,
  C MORPH Python, D MORPH TeX, E MORPH discourse, F combined) with separate
  deterministic-compiler and reverse-compilation benchmarks; fairness and
  certification rules (statement-preservation checks and axiom audits applied
  to every arm); frozen statement reference; preflight validation; fail-fast
  baseline harness; qwen3.5 same-tag re-pull provenance with preserved
  superseded records.
* **Development-model provenance** (`5093f7e`): `docs/DEVELOPMENT_MODEL_PROVENANCE.md`
  and `benchmarks/development_models.json` — locally hosted Qwen development
  strictly separated from benchmark subjects; earlier AGY-assisted Rounds 1–5
  history preserved; no retroactive exclusive-local claim.
* **Frozen baseline execution**: pilot **120/120 cells** gate passed (`5a06b51`);
  execution-state snapshot (`14c4a76`); full **40-problem suite 480/480 cells**
  (40 problems × 3 reference models × 4 arms A/B/C/E) at frozen compiler
  `1527c98`, gate derived **PASSED** (`869ec68`); tables and SVG charts
  regenerated from machine-readable records (`1cb5dcf` for Round 7 provenance
  reflection). Arms D/F remain explicitly pending implementation per the
  frozen protocol — never silently excluded. Raw records preserved under
  `benchmarks/results/round07/`.
* **Post-hoc oracle-union analysis** (descriptive, added with the reporting
  erratum): Arm B vs Arm E success sets for `qwen3.5:9b` are complementary
  (8 both / 12 B-only / 12 E-only / 8 both-fail; union 32/40). The 32/40
  figure is explicitly labeled a **post-hoc oracle union**, not an
  experimentally demonstrated adaptive-routing success rate.

## Implementation Round 8 — Certificate Reconstruction, Structured Discourse, Certified Matrix Semantics, Environment-Backed Linking & TeX Proof Frontend

Development model: locally hosted `qwen4:35b-a3b-mlx-bf16` (resident instance;
see `docs/DEVELOPMENT_MODEL_PROVENANCE.md`). Compiler milestones executed on
top of the frozen baseline:

* **M1 — Arithmetic certificate reconstruction** (`f1a7be3`, **OB-R6-01 discharged**):
  ring normal-form chains and hypothesis-free integer difference certificates
  (`src/morph/reverse/normal_form.py`); `src/lean/MorphArithmetic.lean` (18th
  module) with J4 `normal_form_chain_sound` (axiom-free) and J5
  `difference_certificate_{lt,le,gt,ge,eq,ne}` (`[propext, Quot.sound]`);
  10/10 round-trip targets re-verified; reconstructed steps labeled
  `CERTIFIED_ALTERNATIVE_DERIVATION`; 23 new tests.
* **M2 — Structured case analysis & induction** (`d86605d`, **OB-R6-02 discharged**):
  capture-avoiding named substitution (`src/morph/semantics/substitution.py`),
  genuine `Nat.rec` induction decoding behind motive-is-goal and
  motive-instance-consistency gates, machine-checked case conditions;
  `struct_04_case_sign`, `struct_06_ind_add_zero`, `struct_07_ind_zero_add`
  kernel `ROUND_TRIP_VERIFIED` with explicit justification; 24 new tests.
* **M3 — Certified exact 2×2 matrix fragment** (`e7d5fb3`, **advances OB-R4-02**):
  `src/lean/MorphMatrixCert.lean` (19th module; 40 build jobs) — independent
  matrix model, non-circular `MatSemanticallyEquivalent`, two-environment
  soundness, `noBinderCapture`, axiom-free `evalMat2_eq_denoteMat` bridge;
  kernel-enforced matrix certificates in emitted Lean; 22 new tests.
* **M4 — Environment-backed Mathlib semantic linker** (`b1321a8`,
  **OB-R6-03 discharged**): persistent version-keyed theorem index (504,733
  theorems; 37,769 unsafe names skipped and counted; schema v2); exact-module
  verification; whole-environment bounded search; retrieval-source honesty in
  `describe_theorem`; end-to-end Cauchy–Schwarz `PROVED` via
  `abs_real_inner_le_norm`, honest `UNKNOWN_THEOREM` with
  `MORPH_NO_ENV_INDEX=1`; 14 new tests; measured costs in
  `benchmarks/results/round08/env_index_report.json`.
* **Benchmark reporting erratum** (`8036ec8`; published to public `main` as
  `f9b580a`, recorded `d3f024e`): repaired invalid `[0–0]` Wilson confidence
  intervals (20/40 → ≈35.2–64.8%); silent fallback eliminated — invalid
  intervals are now explicit report-generation failures; added the verified
  paired complementarity analysis; 14 reporting tests; `--check` 42/42.
* **Author & citation metadata correction** (`8b9a1a3`): canonical
  bibliographic naming (`family-names: "Junhu"`, `given-names: "Park"`),
  SPDX `BSD-3-Clause`, citation examples; historical records preserved.
* **M5a — TeX proof-environment frontend** (`ed0795a`): two proof shapes
  (theorem environment + bare proof environment; proof-environment-only
  controlled discourse), line-preserving discourse lowering with span remap,
  statement-integrity gates, brace tightening; 54 new tests including
  4 kernel-verified end-to-end compilations; report
  `docs/ROUND8_TEX_PROOF_FRONTEND.md`.
* **Test-infrastructure fix** (`8b5f597`): Round 1 translator test collection
  repaired (assignment-only sources); full-suite collection 240 → **243**.
* **Documentation consolidation** (this round's final commit): README §3/§4
  rewrite (structured foundations + original contributions), theorem inventory
  and foundations extended to Rounds 6–8, ledger/progress/changelog entries,
  Round 7 manifest metadata resolution, `benchmarks/results/round08/CORRECTIONS.md`
  (M4 commit-amendment provenance), canonical "off-the-shelf local models
  without MORPH-specific fine-tuning" phrasing.
* **Public CI verification** (`8868cdc`): pinned `lean-toolchain`
  (v4.36.0); `benchmarks/scripts/audit_axioms.py` per-declaration transitive
  axiom audit — **142/142 PASS** (only `{propext, Quot.sound, Classical.choice}`;
  profiles 59× classical / 38× none / 26× propext / 19× Quot.sound+propext);
  `lean-core-verification.yml` (build with warning/error enforcement + audit +
  full suite + report check + 5 deterministic demos, no LLM required) and
  dispatch-only experimental `mathlib-profile.yml` (pinned Mathlib
  v4.35.0-rc2 via `lake exe cache get`); five Mathlib-dependent test methods
  gated after clean-checkout simulation; `docs/AXIOM_AUDIT.md` generated.
* **Post-milestone frozen benchmark rerun** (runner `3092b44`, reporting
  `63da155`): identical frozen protocol re-executed at Round 8 HEAD —
  **480/480 cells**, gate PASSED, wall 1974.5 s. Frozen → rerun
  kernel-verified /40: llama3.1:8b A 1→1, B 5→5, C 7→7, E 9→9 (bit-identical);
  qwen3.5:9b A 12→10, B 20→20, C 12→8, E 20→21 (backend nondeterminism under
  fixed controls); qwen3.5:4b A 1→1, B 0→0, C 6→6, E 3→3 (bit-identical).
  Paired exact McNemar all non-significant (p ≥ 0.289): no superiority or
  degradation claimed in either direction. Longitudinal development-suite
  comparison — **not** a held-out evaluation. Arms D/F remain pending with no
  placeholder numbers. Headline numbers generated exclusively by
  `report_benchmarks.py` (module 21/21 OK; `--check` 42/42 + round08 identity).
* **Round 8 verification**: `lake build Morphed` **19 modules, 40 jobs, 0
  errors/warnings**; full regression suite **250/250 OK** (243 + 7 Round 8
  reporting tests); report consistency check **42/42** historical claims plus
  round08 protocol identity; obligations discharged OB-R6-01/OB-R6-02/OB-R6-03,
  OB-R4-02 advanced (matrix instance); consolidated `v0.7.0` candidate
  prepared — **unpublished pending explicit author authorization**.
