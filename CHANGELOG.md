# Changelog

All notable research and engineering milestones of MORPH are documented in this file.
Versioning tracks private research milestones and does not imply production readiness or complete mathematical coverage.

## [Unreleased] — Round 8 (in progress): Higher-Order Semantics & Certificate Reconstruction

### M1 — Arithmetic Certificate Reconstruction (OB-R6-01 discharged, 2026-12-08)
- **Ring normal-form chains**: hypothesis-free equations over genuine commutative-ring binders (`Int`/`Rat`/`Real`/`Complex`) now emit explicit discourse chains `Have h_nf_lhs: L = N.` / `Have h_nf_rhs: R = N.` / `Since h_nf_lhs, h_nf_rhs, h_final: L = R.`, computed by an exact integer-polynomial engine (coefficient-exact comparison; Lean's `ring` never invoked).
- **Linear difference certificates**: hypothesis-free relational goals over `Int` binders emit `Have h_diff: (R - L) = c.` / `Since h_diff, h_final: <goal>.` with the full orientation table (`lt`/`le`/`gt`/`ge`/`eq`/`ne`); sound-but-incomplete by design (non-constant differences honestly yield no certificate).
- **Plumbing gate**: traces whose only non-intro steps cite pure tactic plumbing (named decidability heads `Decidable.byContradiction`/`byCases`/`decide`, `of_decide_eq_true`, plus anonymous tactic-synthesized `<theorem>._proof_…` auxiliary declarations created by `omega` for `≠` goals) are superseded by statement-driven certificates when available; otherwise untouched.
- **Integrity gates**: discourse chains emit only when machine-readable certificate data is present and consistent with claim strings and the realized goal; corrupted data falls through to the honest note path.
- **`src/lean/MorphArithmetic.lean`** (18th module; 38 build jobs): J4 `normal_form_chain_sound` (axiom-free), J5 `difference_certificate_{lt,le,gt,ge,eq,ne}` (`[propext, Quot.sound]`).
- **Verification**: 10/10 round-trip targets re-verified (`benchmarks/round8_roundtrip_results.json`; Round 6 results preserved); `elem_01_sq_sum`/`elem_14_int_succ_lt`/`elem_15_int_odd_ne_even` now fully justified; suite **112/112 OK** (23 new Round 8 tests); report `docs/ROUND8_CERTIFICATE_RECONSTRUCTION.md`.
- **Honesty**: all reconstructed chain steps are `CERTIFIED_ALTERNATIVE_DERIVATION` — never an exact recovery of `ring`/`omega` internals; `Nat` binders, hypothesis-bearing goals, and resource-capped expressions are honestly excluded (boundaries documented).

### M2 — Structured Case Analysis & Induction (OB-R6-02 discharged, 2026-12-08)
- **Case-split discourse emission**: decompiled `Classical.byCases`/`Decidable.byCases`/`dite` splits now emit the explicit controlled structure `Consider two cases: <cond>.` / `Case 1 (h_pos): …` / `Case 2 (h_neg): …`. The condition is the machine-checked `case_condition` `PropExpr` (never prose scraped from a branch label), so the emitted discourse re-parses to the same condition and the DRT scope/discharge gates apply unchanged. Branch-internal traces are deliberately not rendered: branch conclusions are re-derived kernel-checkable obligations (backed by `Morph.Metatheory.scoped_case_split_sound` + `scope_weakening`).
- **Genuine `Nat.rec` induction decoding**: the extracted motive is beta-instantiated at `0`, `k`, and `k + 1` by a new capture-avoiding named-substitution engine (`src/morph/semantics/substitution.py`; quantifier/lambda capture avoidance, shadowed binders, and a `SubstitutionUnsupported` guard for binder types mentioning the substituted name). The induction variable is resolved from the recursor target through the ambient binder context. A conservative motive-is-goal syntactic gate refuses goal-family discourse for non-matching motives; unrecognizable shapes yield an honest `PARTIAL_EXPLANATION` disclosure — fabricated placeholder branches are gone.
- **Induction discourse emission**: `By induction on <n>:` / `Base case: <base>.` / `Inductive step (k, ih): <step>.` with faithful motive instances; a data-consistency integrity gate re-checks that the three motive instances agree under `k`-substitution before emission, and fresh successor/IH names are chosen under collision.
- **Compression propagation**: `case_condition` and `induction_data` survive certified exposition compression (branch-bearing reconstruction path).
- **Honesty fix**: hand-written `rfl` proof terms now decode as definitional-equality steps (previously mislabeled theorem references).
- **Verification**: kernel round trips `struct_04_case_sign` (case split), `struct_06_ind_add_zero` and `struct_07_ind_zero_add` (induction) — all `ROUND_TRIP_VERIFIED` with `justification_complete=True`, no unresolved obligations; `struct_05_nested_cases` (conjunction of cross-theorem subproofs) keeps the honest disclosure note and `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` obligation. 10/10 Round 5 targets re-verified unchanged. Suite **136/136 OK** (24 new Round 8 M2 tests). Report: `docs/ROUND8_STRUCTURED_DISCOURSE.md`.

### M3 — Certified Exact 2×2 Matrix Fragment (OB-R4-02 advanced, 2026-12-09)
- **`src/lean/MorphMatrixCert.lean`** (19th module; 40 build jobs; 0 errors/warnings): independent compositional model of exact 2×2 matrices (`Mx4` with entrywise `mxAdd/mxSub/mxMul/mxTranspose/mxTrace/mxDet`), fragment syntax (`MatExpr`/`ScalExpr`/`MatProp`), name-erased monomorphic certificates, executable `decide`-able validator (`validateMatStmtCert`), and machine-checked soundness theorems with **zero `sorry`, zero custom axioms**. `MatSemanticallyEquivalent` is a direct semantic bi-implication under the independent denotation — never defined in terms of validation (non-circularity). Recursive soundness carries **two environments + `MatEnvAgrees`** (a single shared environment would be unsound for binder rename chains); `noBinderCapture` rejects captured correspondences; the faithful bridge to `Morph.Mat2` (`evalMat2_eq_denoteMat`, axiom-free) ties the model to the runtime type. Certificate obligations depend only on the policy-standard `[propext, Classical.choice, Quot.sound]` set — isolated-source investigation shows the profile comes from Lean core `String` `BEq`/`List.lookup` reduction and matches the scalar `validateStmtCert` obligations exactly (matrix fragment adds nothing new).
- **Matrix certificate builder**: `MatrixCertificateBundle` + `build_matrix_translation_certificate` (`src/morph/passes/cert_builder.py`) walks source statement and target IR in parallel over `Mat2[Int/Nat/Rat]` binders (exact entry-type equality required), emitting `.meq`/`.seq`/`.mtr`/`.sdet`/`.strace`/`.sadd`/`.smul`/`.impP` certificates; binder names may differ between source and target (the validator derives correspondence from the `forallMat` structure). Every `None` result is an explicit unsupported reason (matrix literals, general dimensions, mixed/`Real`/`Complex` entries, scalar literals, subspaces, linear maps, finite sums, analytic functions) — never a silent drop, never "statement false".
- **Kernel obligation emission**: supported matrix statements emit `<name>_mat_src/_mat_tgt/_mat_cert` plus `<name>_mat_cert_valid := by decide` and `<name>_mat_sem_equiv` (from `validateMatStmtCert_sound`) in the same compiled file; the `MorphMatrixCert` import is emitted **only when the fragment applies**, keeping scalar-only output byte-identical to Round 7. `equivalence_certified` now includes the matrix disjunct — sound because the obligations are kernel-enforced within the same file (a failing `decide` fails verification).
- **`try grind` tactic-sequence fix**: `_tactic_for_matrix` guards the trailing `grind` against the entrywise `simp` pass already closing the goal (e.g. `transpose (transpose A) = A` previously failed with "no goals to be solved"); kernel-checked that `try grind` does not hide genuine failures (unsolved goals still error).
- **Reverse decoding**: `Morph.Mat2` binder types decode to `Mat2Type`; `Morph.Mat2.det/trace/transpose/mk` heads decode to fragment `CallExpr`s; probe theorems `mt_det_transpose`/`mt_trace_id` reach `fully_decoded=True` + `ROUND_TRIP_VERIFIED` with clean axioms.
- **Verification**: 7 matrix identities compile `PROVED` with kernel-verified matrix certificates (distributivity, det-multiplicativity, trace-additivity, transpose involution, det-transpose, assumption-folded det-congruence, `Mat2[Nat]` trace commutativity); kernel adversarial controls (corrupted certificate, mutated statement, binder capture) rejected; pure renaming validated positively. 22 new tests (`tests/test_round8_matrix_certification.py`); suite **158/158 OK**. Report: `docs/ROUND8_NONSCALAR_CERTIFICATION.md`. **OB-R4-02 advanced (matrices instance); Hilbert spaces, filters, measures, and abstract Mathlib spaces remain open.**

## [v0.6.0] — 2026-12-07 (Round 6: Justification-Preserving Round-Trip, Trust-Boundary Closure & Local-Model Self-Hosting Pilot)

### Fixed
- **OB-R5-02 discharged**: the last two open true-round-trip targets (`elem_07_am_gm_2`, `elem_11_rat_div_cancel`) now reach `ROUND_TRIP_VERIFIED` with explicit kernel-checkable justification chains (10/10 targets verified against the actual Lean 4 kernel).
- **Vacuous-QED exposition eliminated**: a bare `Therefore <goal>. QED.` without reconstructible steps is never emitted; incomplete justifications produce explicit `# [MORPH] derivation note` lines and `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` trust-ledger obligations.
- **Opaque tactic-certificate wrapper suppression**: traces whose only non-intro step is a wrapper (`le_of_not_gt`, `of_eq_true`, `id`, `congrArg`) with kernel `proof_deps` family evidence are replaced by honestly labeled family reconstruction instead of an unjustified `VERIFIED_THEOREM_REFERENCE`.
- **`lean-mathlib` profile separation**: MORPH-local `Morph.*` names are never emitted into a Mathlib-workspace target (previously produced `sorryAx`-dependent artifacts); theorem references resolve against the live environment or fail honestly (`UNKNOWN_THEOREM`); resolved reference modules are imported by the generated file.
- **Emitter tactic sequencing**: `field_simp; ring` → `field_simp <;> ring` (`field_simp` may already close the goal).
- **Fabrication vector closed**: the substring-style AM-GM fragment gate is replaced by a structural (association/commutativity-aware) match; its necessity is proven by kernel-checked counterexample J3.

### Added
- **`src/lean/MorphJustification.lean`** (17th module; 36 build jobs; 0 errors/warnings; axioms `[propext, Classical.choice, Quot.sound]`): J1 `sos_chain_inference_preserving` (premise-driven emitted-chain soundness), J2 `chain_premises_kernel_discharged` (emitted premises are `MorphRuntime` theorems), J3 `loose_fragment_not_inferential` (Int counterexample x=5, y=z=1).
- **Explicit-justification controlled discourse**: `By theorem sq_nonneg(a - b), h_sos / Have h_expand / Since h_sos, h_expand, h_final` chains and `Since <nonzero>, h_field` field steps; `GeneratedDiscourse.justification_complete` / `discourse_notes`; TeX/Markdown derivation-note rendering.
- **Shared-grammar parity**: `Have <h>: <prop>.` marker added to the Lambek grammar and the rich re-parser (with DRS fact registration).
- **9 Round 6 tests** (`tests/test_round6_justification_roundtrip.py`); suite **89/89**.
- **Verification artifacts**: `benchmarks/round6_roundtrip_verification.py` + `round6_roundtrip_results.json` (10/10); `benchmarks/round6_local_model_pilot.py` + `round6_local_model_pilot_results.json` + 52 raw artifacts in `round6_pilot_artifacts/`.
- **9 Round 6 reports** (`docs/ROUND6_*.md`): baseline audit, trust-boundary map, bidirectional theorems, compiler improvements, local-model experiment, counterexamples, verification, remaining obligations, final verdict.

### Measured (local-model self-hosting pilot, `qwen4:35b-a3b-nvfp4`, N=10)
- Direct Lean 5/10 (50%); MORPH Python 6/10 (60%, **100% statement-certified**); MORPH Discourse 5/10 (50%, **100% certified**, best first-pass 4/10); deterministic reverse interpretation 27/27 clean-axiom extractions; true round-trip of compiled output **6/6**. Live integrity catches: 2 statement-drift attempts and 2 `sorry` attempts detected and never counted as success. Effective context inspected at 131,072 tokens (the reported 1M window was not assumed).

### License & Public Preview (2026-12-08)
- **LICENSE**: BSD 3-Clause License added (© 2026 Park Junhu), selected by the author.
- **Visibility**: repository `nllerpark/MORPH` flipped from private to **public** on explicit author authorization (independent public research preview; sole target).
- **Docs**: README/`docs` licensing statements updated from "licensing undecided" to BSD 3-Clause; `docs/RELEASE_PREVIEW.md` publication record added; historical audit preserved with addendum (`docs/REPOSITORY_AUDIT.md`).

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
