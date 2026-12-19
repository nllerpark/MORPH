# MORPH Mathematical Foundations & Exhaustive 467-Declaration Index

This document synthesizes the mathematical and theoretical foundations of MORPH
and provides an **exhaustive index of all `467` audited top-level `theorem`
declarations** across all `32` Lean 4 modules (`lean_lib Morphed`, Lean `v4.36.0`,
`0` `lemma`, `0` `sorryAx`, `0` custom axioms; audited in
[AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md)).

## Trust & Implementation Discipline

- **Directly wired in production Python (`src/morph/`)**:
  - `MorphRawSourceParser.lean` (`certifyRawSource_sound`) & `MorphNatArithmetic.lean` (`certifyRawNatSource_sound`): invoked directly by `MorphCompiler.compile_and_verify` on unmodified raw source strings via `src/morph/passes/lean_translation_bridge.py` (`translation_boundary = "verified_lean_executable"`).
  - `MorphSerializedWire.lean` (`certificate_source_semantics`): invoked by `src/morph/reverse/dependent_nat_bridge.py` on closed `Nat`/`Fin`/`Pi` wire nodes.
  - `MorphRuntime.lean`: imported by emitted `lean-core` proofs.
- **Formally verified canonical codec (NOT wired in production)**:
  - `MorphSymbolicRoundtrip.lean` proves universal symbolic roundtrip (`∀ w, CanonicalWireWF w → parseCanonicalSource (encodeCanonicalSource w) = some w`). It is **not** wired into `MorphCompiler` and must not be conflated with the production raw-source parsers.
- **PRISM / MDL / Information-Theoretic Results vs. Implemented Mechanisms**:
  - Theorems in `MorphInformation.lean`, `MorphRepComplexity.lean`, and `MorphExpositionCompression.lean` (including `sufficiency_not_logical_validity`, `zero_distortion_cardinality_bound`, `mdl_amortized_dominance`, `dag_sharing_sound`, and `context_pressure_scheduling_reduction`) are **mathematical results on abstract models**.
  - Production Python implements bounded runtime mechanisms (`src/morph/information/metrics.py`, `src/morph/information/semantic_compression.py`, `src/morph/passes/context_pressure_scheduling.py`) verified by deterministic tests (`422/422` passing); these runtime mechanisms do **not** carry a mechanized refinement proof to the information-theoretic bounds, and statistical/MDL compression is **never** treated as proof validity (`statistical_sufficiency_not_proof_validity`).

---

## 1. Core Semantics, Integrity & Runtime Foundations (`4` Modules, `34` Theorems)

- **Theoretical scope**: Abstract typing/evaluation integrity, categorical representation boundaries, and executable runtime arithmetic/matrix lemmas imported by emitted `lean-core` proofs.
- **Implementation correspondence**: Direct Lean import for `MorphRuntime.lean` (`src/morph/backend/lean_emitter.py`); abstract specification models for `Morphed.lean`, `SemanticIntegrity.lean`, and `RepresentationBoundary.lean`.

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 1 | `Morphed.eval_int` | `Morphed.lean` | `propext` |
| 2 | `tr_preserves_eval` | `SemanticIntegrity.lean` | `propext` |
| 3 | `tr_preserves_type` | `SemanticIntegrity.lean` | `none` |
| 4 | `preserves_comp` | `RepresentationBoundary.lean` | `propext` |
| 5 | `representation_boundary_integrity` | `RepresentationBoundary.lean` | `propext` |
| 6 | `Morph.Mat2.add_def` | `MorphRuntime.lean` | `none` |
| 7 | `Morph.Mat2.det_mul` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 8 | `Morph.Mat2.det_transpose` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 9 | `Morph.Mat2.mul_def` | `MorphRuntime.lean` | `none` |
| 10 | `Morph.Mat2.trace_add` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 11 | `Morph.Mat2.trace_mul_comm` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 12 | `Morph.Mat2.transpose_transpose` | `MorphRuntime.lean` | `none` |
| 13 | `Morph.add_sq_expand` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 14 | `Morph.am_gm_two` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 15 | `Morph.div_mul_cancel` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 16 | `Morph.div_pos_of_pos` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 17 | `Morph.exact_decide` | `MorphRuntime.lean` | `none` |
| 18 | `Morph.finSumNat_add` | `MorphRuntime.lean` | `Quot.sound, propext` |
| 19 | `Morph.finSumNat_const` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 20 | `Morph.four_mul_le_add_sq` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 21 | `Morph.gauss_sum_nat` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 22 | `Morph.int_am_gm_two` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 23 | `Morph.int_sq_nonneg` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 24 | `Morph.inv_pos_of_pos` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 25 | `Morph.le_of_lt` | `MorphRuntime.lean` | `propext` |
| 26 | `Morph.lt_of_le_of_ne` | `MorphRuntime.lean` | `propext` |
| 27 | `Morph.mul_nonneg_of_nonneg` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 28 | `Morph.mul_self_nonneg` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 29 | `Morph.ne_zero_of_pos` | `MorphRuntime.lean` | `propext` |
| 30 | `Morph.ordered_field_nonvacuous` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 31 | `Morph.pos_mul_pos` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 32 | `Morph.sq_nonneg` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 33 | `Morph.sub_sq_expand` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |
| 34 | `Morph.sum_sq_nonneg` | `MorphRuntime.lean` | `Classical.choice, Quot.sound, propext` |

## 2. Forward Metatheory, Certificates & Scoped Logic (`6` Modules, `65` Theorems)

- **Theoretical scope**: Type soundness, statement preservation, scoped case splits, polynomial/difference arithmetic certificates, `2×2` exact matrix certificates, and conservative scoped implicational logic with sort-valued observational audit.
- **Implementation correspondence**: Abstract Lean models validated against Python (`src/morph/passes/cert_builder.py`, `src/morph/frontends/python_frontend.py`) via deterministic tests; no mechanized refinement proof for Python fallback paths.

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 35 | `Morph.Metatheory.TelescopeBridge.append` | `MorphMetatheory.lean` | `none` |
| 36 | `Morph.Metatheory.TelescopeBridge.localIndex_extend_fresh` | `MorphMetatheory.lean` | `propext` |
| 37 | `Morph.Metatheory.TelescopeBridge.substituteDomain_id_above_scope` | `MorphMetatheory.lean` | `propext` |
| 38 | `Morph.Metatheory.TelescopeBridge.substituteDomain_preserves_binder_id` | `MorphMetatheory.lean` | `none` |
| 39 | `Morph.Metatheory.TelescopeBridge.substituteDomain_preserves_bindingScoped_of_id_above_scope` | `MorphMetatheory.lean` | `propext` |
| 40 | `Morph.Metatheory.TelescopeBridge.substituteDomain_preserves_dependencies` | `MorphMetatheory.lean` | `none` |
| 41 | `Morph.Metatheory.TelescopeBridge.substituteDomain_preserves_dictionary` | `MorphMetatheory.lean` | `none` |
| 42 | `Morph.Metatheory.TelescopeBridge.substituteDomains_preserves_identity_traces` | `MorphMetatheory.lean` | `Quot.sound, propext` |
| 43 | `Morph.Metatheory.ctxHolds_restrict` | `MorphMetatheory.lean` | `Classical.choice, Quot.sound, propext` |
| 44 | `Morph.Metatheory.envMatches_cons` | `MorphMetatheory.lean` | `Quot.sound, propext` |
| 45 | `Morph.Metatheory.frontend_independence` | `MorphMetatheory.lean` | `none` |
| 46 | `Morph.Metatheory.independent_swap_sound` | `MorphMetatheory.lean` | `Classical.choice, Quot.sound, propext` |
| 47 | `Morph.Metatheory.morphed_type_soundness` | `MorphMetatheory.lean` | `Quot.sound, propext` |
| 48 | `Morph.Metatheory.scope_weakening` | `MorphMetatheory.lean` | `none` |
| 49 | `Morph.Metatheory.scoped_case_split_sound` | `MorphMetatheory.lean` | `Classical.choice, Quot.sound, propext` |
| 50 | `Morph.Metatheory.statement_preservation` | `MorphMetatheory.lean` | `none` |
| 51 | `Morph.Metatheory.validBlock_sound` | `MorphMetatheory.lean` | `Classical.choice, Quot.sound, propext` |
| 52 | `Morph.Cert.envAgrees_cons` | `MorphCertValidator.lean` | `Classical.choice, Quot.sound, propext` |
| 53 | `Morph.Cert.envAgrees_identity` | `MorphCertValidator.lean` | `Classical.choice, Quot.sound, propext` |
| 54 | `Morph.Cert.lookup_mem_of_some` | `MorphCertValidator.lean` | `propext` |
| 55 | `Morph.Cert.validateExprCert_sound` | `MorphCertValidator.lean` | `Classical.choice, Quot.sound, propext` |
| 56 | `Morph.Cert.validatePropCert_sound` | `MorphCertValidator.lean` | `Classical.choice, Quot.sound, propext` |
| 57 | `Morph.Cert.validateStmtCert_sound` | `MorphCertValidator.lean` | `Classical.choice, Quot.sound, propext` |
| 58 | `Morph.Cert.validateTyCert_sound` | `MorphCertValidator.lean` | `Quot.sound, propext` |
| 59 | `Morph.Arithmetic.difference_certificate_eq` | `MorphArithmetic.lean` | `Quot.sound, propext` |
| 60 | `Morph.Arithmetic.difference_certificate_ge` | `MorphArithmetic.lean` | `Quot.sound, propext` |
| 61 | `Morph.Arithmetic.difference_certificate_gt` | `MorphArithmetic.lean` | `Quot.sound, propext` |
| 62 | `Morph.Arithmetic.difference_certificate_le` | `MorphArithmetic.lean` | `Quot.sound, propext` |
| 63 | `Morph.Arithmetic.difference_certificate_lt` | `MorphArithmetic.lean` | `Quot.sound, propext` |
| 64 | `Morph.Arithmetic.difference_certificate_ne` | `MorphArithmetic.lean` | `Quot.sound, propext` |
| 65 | `Morph.Arithmetic.normal_form_chain_sound` | `MorphArithmetic.lean` | `none` |
| 66 | `Morph.MatCert.evalMat2_eq_denoteMat` | `MorphMatrixCert.lean` | `none` |
| 67 | `Morph.MatCert.evalMat2_eq_of_denote_eq` | `MorphMatrixCert.lean` | `none` |
| 68 | `Morph.MatCert.evalScal2_eq_denoteScal` | `MorphMatrixCert.lean` | `propext` |
| 69 | `Morph.MatCert.lookup_mem_of_some` | `MorphMatrixCert.lean` | `propext` |
| 70 | `Morph.MatCert.mat2OfMx4_mxAdd` | `MorphMatrixCert.lean` | `none` |
| 71 | `Morph.MatCert.mat2OfMx4_mxDet` | `MorphMatrixCert.lean` | `none` |
| 72 | `Morph.MatCert.mat2OfMx4_mxMul` | `MorphMatrixCert.lean` | `none` |
| 73 | `Morph.MatCert.mat2OfMx4_mxSub` | `MorphMatrixCert.lean` | `none` |
| 74 | `Morph.MatCert.mat2OfMx4_mxTrace` | `MorphMatrixCert.lean` | `none` |
| 75 | `Morph.MatCert.mat2OfMx4_mxTranspose` | `MorphMatrixCert.lean` | `none` |
| 76 | `Morph.MatCert.mat2_ext` | `MorphMatrixCert.lean` | `propext` |
| 77 | `Morph.MatCert.matEnvAgrees_cons` | `MorphMatrixCert.lean` | `Classical.choice, Quot.sound, propext` |
| 78 | `Morph.MatCert.validateMatExprCert_sound` | `MorphMatrixCert.lean` | `Classical.choice, Quot.sound, propext` |
| 79 | `Morph.MatCert.validateMatPropCert_sound` | `MorphMatrixCert.lean` | `Classical.choice, Quot.sound, propext` |
| 80 | `Morph.MatCert.validateMatStmtCert_sound` | `MorphMatrixCert.lean` | `Classical.choice, Quot.sound, propext` |
| 81 | `Morph.MatCert.validateScalExprCert_sound` | `MorphMatrixCert.lean` | `Classical.choice, Quot.sound, propext` |
| 82 | `Morph.ScopedLogic.base_sequent_derivability_iff` | `MorphScopedLogic.lean` | `propext` |
| 83 | `Morph.ScopedLogic.compile_rename` | `MorphScopedLogic.lean` | `Quot.sound` |
| 84 | `Morph.ScopedLogic.compile_subst` | `MorphScopedLogic.lean` | `Quot.sound` |
| 85 | `Morph.ScopedLogic.compile_subst_agrees` | `MorphScopedLogic.lean` | `Quot.sound` |
| 86 | `Morph.ScopedLogic.conservative_roundtrip` | `MorphScopedLogic.lean` | `propext` |
| 87 | `Morph.ScopedLogic.embed_preserves_variable_trace` | `MorphScopedLogic.lean` | `propext` |
| 88 | `Morph.ScopedLogic.eraseTruth_base` | `MorphScopedLogic.lean` | `propext` |
| 89 | `Morph.ScopedLogic.eraseTruth_context` | `MorphScopedLogic.lean` | `propext` |
| 90 | `Morph.ScopedLogic.extension_roundtrip` | `MorphScopedLogic.lean` | `propext` |
| 91 | `Morph.ScopedLogic.liftSub_here` | `MorphScopedLogic.lean` | `none` |
| 92 | `Morph.ScopedLogic.liftSub_there` | `MorphScopedLogic.lean` | `none` |
| 93 | `Morph.IndependentAudit.compile_embed` | `MorphIndependentAudit.lean` | `Quot.sound` |
| 94 | `Morph.IndependentAudit.embed_observational_iff` | `MorphIndependentAudit.lean` | `Quot.sound` |
| 95 | `Morph.IndependentAudit.observational_refl` | `MorphIndependentAudit.lean` | `none` |
| 96 | `Morph.IndependentAudit.observational_symm` | `MorphIndependentAudit.lean` | `none` |
| 97 | `Morph.IndependentAudit.observational_trans` | `MorphIndependentAudit.lean` | `none` |
| 98 | `Morph.IndependentAudit.prop_semantics_collapses_projections` | `MorphIndependentAudit.lean` | `none` |
| 99 | `Morph.IndependentAudit.type_semantics_distinguishes_projections` | `MorphIndependentAudit.lean` | `none` |

## 3. Executable Raw-Source Boundary, Universal Canonical Roundtrip & Certified `Nat` Arithmetic (`5` Modules, `104` Theorems)

- **Theoretical scope**: Total executable Lean reference for TeX `|e|` / `\lvert...\rvert` disambiguation, hygienic anonymous `Since` desugaring, non-tautological certificate boundary separations, direct raw-source `Int`/`Prop` and `Nat` (`\mathbb{N}`, exact truncated `Nat.sub`) compilation, and universal symbolic roundtrip over `CanonicalWireWF`.
- **Implementation correspondence**: **Wired in production**: `MorphRawSourceParser.lean` and `MorphNatArithmetic.lean` are invoked directly by `MorphCompiler.compile_and_verify` via `src/morph/passes/lean_translation_bridge.py` (`translation_boundary = "verified_lean_executable"`). **NOT wired in production**: `MorphSymbolicRoundtrip.lean` is a formally verified canonical codec (`parseCanonicalSource ∘ encodeCanonicalSource = some`) explicitly distinct from the production raw-source parsers.

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 100 | `MorphExecutableRefinement.absInt_nonneg` | `MorphExecutableRefinement.lean` | `Quot.sound, propext` |
| 101 | `MorphExecutableRefinement.absInt_zero` | `MorphExecutableRefinement.lean` | `none` |
| 102 | `MorphExecutableRefinement.certificate_boundary_sound` | `MorphExecutableRefinement.lean` | `none` |
| 103 | `MorphExecutableRefinement.checkCoreTheorem_sound` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 104 | `MorphExecutableRefinement.checkRule_sound` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 105 | `MorphExecutableRefinement.checkSteps_sound` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 106 | `MorphExecutableRefinement.desugarSteps_anon_names_fresh` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 107 | `MorphExecutableRefinement.desugarSteps_length` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 108 | `MorphExecutableRefinement.desugarSteps_preserves_explicit_names` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 109 | `MorphExecutableRefinement.desugarSteps_preserves_proof_semantics` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 110 | `MorphExecutableRefinement.desugarSteps_preserves_props` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 111 | `MorphExecutableRefinement.dirty_axiom_cert_not_sound` | `MorphExecutableRefinement.lean` | `propext` |
| 112 | `MorphExecutableRefinement.discourse_pipeline_sound` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 113 | `MorphExecutableRefinement.drifted_statement_cert_not_sound` | `MorphExecutableRefinement.lean` | `propext` |
| 114 | `MorphExecutableRefinement.emitLeanTarget_preserves_statement` | `MorphExecutableRefinement.lean` | `propext` |
| 115 | `MorphExecutableRefinement.freshFallbackName_not_mem` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 116 | `MorphExecutableRefinement.freshSinceNameAux_not_mem` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 117 | `MorphExecutableRefinement.freshSinceName_not_mem` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 118 | `MorphExecutableRefinement.frontend_equivalence_on_shared_core` | `MorphExecutableRefinement.lean` | `propext` |
| 119 | `MorphExecutableRefinement.le_maxStrLen_of_mem` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 120 | `MorphExecutableRefinement.lookupHyp_mem` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 121 | `MorphExecutableRefinement.nonvacuous_discourse_scoped` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 122 | `MorphExecutableRefinement.nonvacuous_python_scoped_imp` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 123 | `MorphExecutableRefinement.nonvacuous_rejects_false_neg02` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 124 | `MorphExecutableRefinement.nonvacuous_tex_abs_nonneg` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 125 | `MorphExecutableRefinement.nonvacuous_tex_anon_since_T43` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 126 | `MorphExecutableRefinement.normalizeRel_idempotent` | `MorphExecutableRefinement.lean` | `propext` |
| 127 | `MorphExecutableRefinement.normalizeRel_preserves_semantics` | `MorphExecutableRefinement.lean` | `propext` |
| 128 | `MorphExecutableRefinement.parseTexExpr_abs_diff_nonneg` | `MorphExecutableRefinement.lean` | `Quot.sound, propext` |
| 129 | `MorphExecutableRefinement.parseTexExpr_abs_diff_sound` | `MorphExecutableRefinement.lean` | `propext` |
| 130 | `MorphExecutableRefinement.parseTexExpr_explicit_lvert_nested_sound` | `MorphExecutableRefinement.lean` | `propext` |
| 131 | `MorphExecutableRefinement.parseTexExpr_rejects_adjacent_bars` | `MorphExecutableRefinement.lean` | `propext` |
| 132 | `MorphExecutableRefinement.parseTexExpr_rejects_empty_bar` | `MorphExecutableRefinement.lean` | `propext` |
| 133 | `MorphExecutableRefinement.parseTexExpr_rejects_nested_raw_bar` | `MorphExecutableRefinement.lean` | `propext` |
| 134 | `MorphExecutableRefinement.parseTexExpr_rejects_post_operand_bar` | `MorphExecutableRefinement.lean` | `propext` |
| 135 | `MorphExecutableRefinement.parseTexExpr_rejects_unclosed_bar` | `MorphExecutableRefinement.lean` | `propext` |
| 136 | `MorphExecutableRefinement.python_lowering_preserves_goal` | `MorphExecutableRefinement.lean` | `propext` |
| 137 | `MorphExecutableRefinement.python_pipeline_sound` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 138 | `MorphExecutableRefinement.sampleNeg02_semantically_false` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 139 | `MorphExecutableRefinement.syntax_and_ir_alone_not_sound` | `MorphExecutableRefinement.lean` | `propext` |
| 140 | `MorphExecutableRefinement.tex_lowering_preserves_statement_semantics` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 141 | `MorphExecutableRefinement.tex_pipeline_sound` | `MorphExecutableRefinement.lean` | `Classical.choice, Quot.sound, propext` |
| 142 | `MorphExecutableRefinement.tex_rel_ge_normalizes_to_le` | `MorphExecutableRefinement.lean` | `propext` |
| 143 | `Morph.ForwardWire.certifyDecodedWire_checks_exact_core` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 144 | `Morph.ForwardWire.certifyDecodedWire_preserves_source_statement` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 145 | `Morph.ForwardWire.certifyDecodedWire_rejects_false_neg02` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 146 | `Morph.ForwardWire.certifyDecodedWire_rejects_unknown_frontend` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 147 | `Morph.ForwardWire.certifyDecodedWire_rejects_unsupported_real_type` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 148 | `Morph.ForwardWire.certifyForwardWire_checks_exact_core` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 149 | `Morph.ForwardWire.certifyForwardWire_preserves_source_statement` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 150 | `Morph.ForwardWire.certifyForwardWire_sound` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 151 | `Morph.ForwardWire.nonvacuous_decoded_discourse_mp` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 152 | `Morph.ForwardWire.nonvacuous_decoded_python_scoped_imp` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 153 | `Morph.ForwardWire.nonvacuous_decoded_tex_abs_nonneg` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 154 | `Morph.ForwardWire.nonvacuous_decoded_tex_t43_anon_since` | `MorphForwardWire.lean` | `Classical.choice, Quot.sound, propext` |
| 155 | `Morph.RawSource.certifyRawSource_binds_parsed_source` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 156 | `Morph.RawSource.certifyRawSource_preserves_parsed_statement` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 157 | `Morph.RawSource.certifyRawSource_rejects_raw_unknown_frontend` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 158 | `Morph.RawSource.certifyRawSource_sound` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 159 | `Morph.RawSource.encodeRawSource_discourse_mp_nonempty` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 160 | `Morph.RawSource.encodeRawSource_python_nonempty` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 161 | `Morph.RawSource.encodeRawSource_tex_abs_nonempty` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 162 | `Morph.RawSource.encodeRawSource_tex_t43_nonempty` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 163 | `Morph.RawSource.lexTexRawChars_abs_diff_sound` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 164 | `Morph.RawSource.lexTexRawChars_encode_roundtrip_abs_diff` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 165 | `Morph.RawSource.lexTexRawChars_lvert_nested_sound` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 166 | `Morph.RawSource.lexTexRawChars_rejects_ambiguous_nested_bar` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 167 | `Morph.RawSource.lexTexRawChars_rejects_float_literal` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 168 | `Morph.RawSource.lexTexRawChars_rejects_implicit_product` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 169 | `Morph.RawSource.lexTexRawChars_rejects_unknown_macro` | `MorphRawSourceParser.lean` | `Classical.choice, Quot.sound, propext` |
| 170 | `Morph.SymbolicRoundtrip.certifyCanonicalSource_encode_ok` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 171 | `Morph.SymbolicRoundtrip.certifyCanonicalSource_sound` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 172 | `Morph.SymbolicRoundtrip.digitChar_isDigit` | `MorphSymbolicRoundtrip.lean` | `Quot.sound, propext` |
| 173 | `Morph.SymbolicRoundtrip.expectChars_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 174 | `Morph.SymbolicRoundtrip.nonvacuous_wf_discourse_mp` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 175 | `Morph.SymbolicRoundtrip.nonvacuous_wf_python_scoped_imp` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 176 | `Morph.SymbolicRoundtrip.nonvacuous_wf_tex_abs_nonneg` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 177 | `Morph.SymbolicRoundtrip.parseCanonAssm_encodeCanonAssm_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 178 | `Morph.SymbolicRoundtrip.parseCanonBinder_encodeCanonBinder_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 179 | `Morph.SymbolicRoundtrip.parseCanonExpr_encodeCanonExpr_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 180 | `Morph.SymbolicRoundtrip.parseCanonProp_encodeCanonProp_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 181 | `Morph.SymbolicRoundtrip.parseCanonRule_encodeCanonRule_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 182 | `Morph.SymbolicRoundtrip.parseCanonStep_encodeCanonStep_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 183 | `Morph.SymbolicRoundtrip.parseCanonicalChars_encodeCanonicalChars` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 184 | `Morph.SymbolicRoundtrip.parseCanonicalSource_encodeCanonicalSource` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 185 | `Morph.SymbolicRoundtrip.parseFrontendTag_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 186 | `Morph.SymbolicRoundtrip.parseIdent_append` | `MorphSymbolicRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 187 | `Morph.SymbolicRoundtrip.parseInt_encodeInt_append` | `MorphSymbolicRoundtrip.lean` | `Quot.sound, propext` |
| 188 | `Morph.SymbolicRoundtrip.parseItemList_encodeItemList_append` | `MorphSymbolicRoundtrip.lean` | `Quot.sound, propext` |
| 189 | `Morph.SymbolicRoundtrip.parseNatAcc_append` | `MorphSymbolicRoundtrip.lean` | `propext` |
| 190 | `Morph.SymbolicRoundtrip.parseNat_encodeNat_append` | `MorphSymbolicRoundtrip.lean` | `Quot.sound, propext` |
| 191 | `Morph.SymbolicRoundtrip.takeIdentChars_append` | `MorphSymbolicRoundtrip.lean` | `propext` |
| 192 | `Morph.NatArith.adversarial_nat_rejects_unguarded_sub_cancel` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 193 | `Morph.NatArith.certifyRawNatSource_sound` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 194 | `Morph.NatArith.checkNatRule_sound` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 195 | `Morph.NatArith.checkNatSteps_sound` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 196 | `Morph.NatArith.checkNatTheorem_sound` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 197 | `Morph.NatArith.natSub_add_cancel_of_ge` | `MorphNatArithmetic.lean` | `Quot.sound, propext` |
| 198 | `Morph.NatArith.natSub_differs_from_intSub` | `MorphNatArithmetic.lean` | `none` |
| 199 | `Morph.NatArith.natSub_truncates_when_le` | `MorphNatArithmetic.lean` | `Quot.sound, propext` |
| 200 | `Morph.NatArith.nonvacuous_nat_sub_add_cancel` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 201 | `Morph.NatArith.nonvacuous_nat_trunc_sub_zero` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |
| 202 | `Morph.NatArith.normalizeNatRel_preserves_semantics` | `MorphNatArithmetic.lean` | `propext` |
| 203 | `Morph.NatArith.sampleNatFalseUnguardedCancel_semantically_false` | `MorphNatArithmetic.lean` | `Classical.choice, Quot.sound, propext` |

## 4. Scheduling, Experimental Lambek Calculus & Controlled Discourse (`3` Modules, `30` Theorems)

- **Theoretical scope**: Admissible topological scheduling invariance for independent proof DAG steps, compositional Lambek calculus parsing, and Discourse Representation Structure (DRS) lexical scope discipline.
- **Implementation correspondence**: Experimental at the language/structural design level (`src/morph/frontends/discourse_frontend.py`, `src/morph/linguistics/discourse_context.py`, `src/morph/passes/dependency.py`). Formal models establish structural properties of restricted controlled fragments, not unrestricted natural language.

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 204 | `Morph.Scheduling.adjSwap_mem` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 205 | `Morph.Scheduling.adjacent_swap_preserves_admissible` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 206 | `Morph.Scheduling.admissible_of_append_head` | `MorphScheduling.lean` | `propext` |
| 207 | `Morph.Scheduling.bubble_to_front` | `MorphScheduling.lean` | `none` |
| 208 | `Morph.Scheduling.connected_by_independent_swaps` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 209 | `Morph.Scheduling.exists_admissible_schedule` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 210 | `Morph.Scheduling.global_scheduling_invariance` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 211 | `Morph.Scheduling.independent_symm` | `MorphScheduling.lean` | `none` |
| 212 | `Morph.Scheduling.mem_split_list` | `MorphScheduling.lean` | `propext` |
| 213 | `Morph.Scheduling.perm_remove_head` | `MorphScheduling.lean` | `propext` |
| 214 | `Morph.Scheduling.scoped_block_scheduling_invariance` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 215 | `Morph.Scheduling.swapChain_cons` | `MorphScheduling.lean` | `none` |
| 216 | `Morph.Scheduling.swapChain_preserves_admissible` | `MorphScheduling.lean` | `Classical.choice, Quot.sound, propext` |
| 217 | `Morph.Scheduling.swapChain_trans` | `MorphScheduling.lean` | `none` |
| 218 | `Morph.Scheduling.valid_under_admissible_schedule` | `MorphScheduling.lean` | `propext` |
| 219 | `Morph.Linguistics.compile_preserves_id` | `MorphLambek.lean` | `none` |
| 220 | `Morph.Linguistics.compositionality_ldiv` | `MorphLambek.lean` | `none` |
| 221 | `Morph.Linguistics.compositionality_rdiv` | `MorphLambek.lean` | `none` |
| 222 | `Morph.Linguistics.grammatical_not_logically_valid` | `MorphLambek.lean` | `none` |
| 223 | `Morph.Linguistics.sem_comp_assoc` | `MorphLambek.lean` | `none` |
| 224 | `Morph.Linguistics.sem_comp_id` | `MorphLambek.lean` | `none` |
| 225 | `Morph.Linguistics.sem_id_comp` | `MorphLambek.lean` | `none` |
| 226 | `Morph.Discourse.attr_div_sound` | `MorphDiscourse.lean` | `Classical.choice, Quot.sound, propext` |
| 227 | `Morph.Discourse.deriveEstablished_preserves_wf` | `MorphDiscourse.lean` | `Classical.choice, Quot.sound, propext` |
| 228 | `Morph.Discourse.discharged_hyp_inaccessible` | `MorphDiscourse.lean` | `Classical.choice, Quot.sound, propext` |
| 229 | `Morph.Discourse.emptyDRS_wf` | `MorphDiscourse.lean` | `Quot.sound, propext` |
| 230 | `Morph.Discourse.introAssumption_preserves_wf` | `MorphDiscourse.lean` | `none` |
| 231 | `Morph.Discourse.introEntity_preserves_wf` | `MorphDiscourse.lean` | `none` |
| 232 | `Morph.Discourse.transduceExpr_preserves_denotation` | `MorphDiscourse.lean` | `Classical.choice, Quot.sound, propext` |
| 233 | `Morph.Discourse.transduceProp_preserves_denotation` | `MorphDiscourse.lean` | `Classical.choice, Quot.sound, propext` |

## 5. Information Theory, PRISM / MDL & Representation Complexity (Theory vs. Implemented Mechanisms) (`3` Modules, `17` Theorems)

- **Theoretical scope**: Information-theoretic sufficiency vs. logical validity, zero-distortion cardinality bounds, Minimum Description Length (MDL) amortized dominance, DAG sharing soundness, certified representation transfer, and context-pressure scheduling reductions.
- **Implementation correspondence**: **Theoretical results vs. implemented mechanisms**: `MorphInformation.lean`, `MorphRepComplexity.lean`, and `MorphExpositionCompression.lean` prove abstract bounds and soundness lemmas on mathematical models (including PRISM/MDL-style representation-complexity tradeoffs and `sufficiency_not_logical_validity`). Production Python implements concrete heuristic/structural mechanisms (`src/morph/information/metrics.py`, `src/morph/information/semantic_compression.py`, `src/morph/passes/context_pressure_scheduling.py`) that compute complexity profiles, share subproof DAG nodes, and schedule steps; these runtime mechanisms are tested deterministically, NOT formally refined to the asymptotic/information-theoretic bounds.

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 234 | `Morph.Information.det_preservation_implies_zero_risk_loss` | `MorphInformation.lean` | `Classical.choice, Quot.sound, propext` |
| 235 | `Morph.Information.fin_pigeonhole` | `MorphInformation.lean` | `Quot.sound, propext` |
| 236 | `Morph.Information.mdl_amortized_dominance` | `MorphInformation.lean` | `Quot.sound, propext` |
| 237 | `Morph.Information.mdl_overhead_counterexample` | `MorphInformation.lean` | `Quot.sound, propext` |
| 238 | `Morph.Information.sufficiency_not_logical_validity` | `MorphInformation.lean` | `Classical.choice, Quot.sound, propext` |
| 239 | `Morph.Information.zero_distortion_cardinality_bound` | `MorphInformation.lean` | `Classical.choice, Quot.sound, propext` |
| 240 | `Morph.Complexity.admin_transfer_and_separation` | `MorphRepComplexity.lean` | `Quot.sound, propext` |
| 241 | `Morph.Complexity.certified_representation_transfer` | `MorphRepComplexity.lean` | `none` |
| 242 | `Morph.Complexity.complexity_transfer_lower_bound` | `MorphRepComplexity.lean` | `Classical.choice, Quot.sound, propext` |
| 243 | `Morph.Complexity.context_pressure_scheduling_reduction` | `MorphRepComplexity.lean` | `Classical.choice, Quot.sound, propext` |
| 244 | `Morph.Complexity.dag_sharing_sound` | `MorphRepComplexity.lean` | `Quot.sound, propext` |
| 245 | `Morph.Complexity.dedupProofs_length_le` | `MorphRepComplexity.lean` | `Quot.sound, propext` |
| 246 | `Morph.Complexity.mem_dedupProofs_iff` | `MorphRepComplexity.lean` | `propext` |
| 247 | `Morph.ExpComp.elimUnusedSteps_length_le` | `MorphExpositionCompression.lean` | `propext` |
| 248 | `Morph.ExpComp.elimUnused_sound` | `MorphExpositionCompression.lean` | `propext` |
| 249 | `Morph.ExpComp.eqChain_compression_sound` | `MorphExpositionCompression.lean` | `propext` |
| 250 | `Morph.ExpComp.shortest_not_clearest_tradeoff` | `MorphExpositionCompression.lean` | `none` |

## 6. Reverse Decompilation, Justification Chains & Bidirectional Roundtrip (`5` Modules, `22` Theorems)

- **Theoretical scope**: Sound decoding of verified Lean expressions, compositional proof decompilation, semantic discourse generation, quotient roundtrip laws, and sum-of-squares / kernel-discharged justification chains.
- **Implementation correspondence**: Implemented in `src/morph/reverse/` (`expression_decoder.py`, `reverse_pipeline.py`, `kernel_certificate.py`) with fail-closed hazard flags for unsupported constructs and opt-in kernel replay; formal theorems establish soundness on stated abstract models.

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 251 | `Morph.Reverse.decodeLeanExpr_sound` | `MorphReverseSemantics.lean` | `Classical.choice, Quot.sound, propext` |
| 252 | `Morph.Reverse.decode_encode_expr` | `MorphReverseSemantics.lean` | `Quot.sound, propext` |
| 253 | `Morph.Reverse.forward_reverse_semantic_stability` | `MorphReverseSemantics.lean` | `Quot.sound, propext` |
| 254 | `Morph.Reverse.reverse_statement_soundness` | `MorphReverseSemantics.lean` | `Classical.choice, Quot.sound, propext` |
| 255 | `Morph.Reverse.unsupported_never_approximated` | `MorphReverseSemantics.lean` | `none` |
| 256 | `Morph.Decomp.compositional_decompilation` | `MorphProofDecompilation.lean` | `none` |
| 257 | `Morph.Decomp.decompile_scope_preservation` | `MorphProofDecompilation.lean` | `propext` |
| 258 | `Morph.Decomp.proof_decompilation_soundness` | `MorphProofDecompilation.lean` | `propext` |
| 259 | `Morph.Decomp.recompileND_sound` | `MorphProofDecompilation.lean` | `propext` |
| 260 | `Morph.SemGen.discourse_non_uniqueness` | `MorphSemanticGeneration.lean` | `none` |
| 261 | `Morph.SemGen.interp_genPhrase` | `MorphSemanticGeneration.lean` | `propext` |
| 262 | `Morph.SemGen.parse_genDiscourseProof` | `MorphSemanticGeneration.lean` | `propext` |
| 263 | `Morph.SemGen.semantic_generation_soundness` | `MorphSemanticGeneration.lean` | `propext` |
| 264 | `Morph.Bidirectional.forward_non_injective_info_loss` | `MorphBidirectional.lean` | `none` |
| 265 | `Morph.Bidirectional.prism_det_exposition_sufficiency` | `MorphBidirectional.lean` | `none` |
| 266 | `Morph.Bidirectional.quotient_roundtrip_id` | `MorphBidirectional.lean` | `Classical.choice, Quot.sound, propext` |
| 267 | `Morph.Bidirectional.reverse_forward_verification` | `MorphBidirectional.lean` | `propext` |
| 268 | `Morph.Bidirectional.roundTripProp_semEquiv` | `MorphBidirectional.lean` | `Classical.choice, Quot.sound, propext` |
| 269 | `Morph.Bidirectional.statistical_sufficiency_not_proof_validity` | `MorphBidirectional.lean` | `none` |
| 270 | `Morph.Just.chain_premises_kernel_discharged` | `MorphJustification.lean` | `Classical.choice, Quot.sound, propext` |
| 271 | `Morph.Just.loose_fragment_not_inferential` | `MorphJustification.lean` | `Classical.choice, Quot.sound, propext` |
| 272 | `Morph.Just.sos_chain_inference_preserving` | `MorphJustification.lean` | `Classical.choice, Quot.sound, propext` |

## 7. Dependent `Nat`/`Fin`/`Pi`/`Sigma`/Subtype Core & Serialized Wire Certificates (`6` Modules, `195` Theorems)

- **Theoretical scope**: Intrinsically typed context-indexed dependent core, simultaneous substitution, codomain transport, `Sigma`/subtype section equivalences, and canonical JSON serialized wire certification for closed `Nat`/`Fin`/`Pi` terms.
- **Implementation correspondence**: **Wired in production**: `MorphSerializedWire.certifyClosedWireWithBinding` (`certificate_source_semantics`) is invoked by `src/morph/reverse/dependent_nat_bridge.py` on closed `Nat`/`Fin`/`Pi` declarations. `MorphDependent.lean`, `MorphDependentCore.lean`, `MorphDependentExtension.lean`, `MorphSerializedDependent.lean`, and `MorphNatWireRoundtrip.lean` provide the supporting metatheory (`Sigma`/subtypes remain formal-model-only for forward compilation).

| # | Declaration | Module | Transitive Axioms |
|---:|---|---|---|
| 273 | `Morph.Dependent.ValEq.of_eq` | `MorphDependent.lean` | `propext` |
| 274 | `Morph.Dependent.cons_envEq` | `MorphDependent.lean` | `propext` |
| 275 | `Morph.Dependent.cons_envEq_valEq` | `MorphDependent.lean` | `propext` |
| 276 | `Morph.Dependent.delEnv_cons` | `MorphDependent.lean` | `propext` |
| 277 | `Morph.Dependent.envEq_refl` | `MorphDependent.lean` | `propext` |
| 278 | `Morph.Dependent.envOf_extSubst_cons` | `MorphDependent.lean` | `Quot.sound, propext` |
| 279 | `Morph.Dependent.eval_envEq` | `MorphDependent.lean` | `propext` |
| 280 | `Morph.Dependent.eval_raiseFrom_cons` | `MorphDependent.lean` | `Quot.sound, propext` |
| 281 | `Morph.Dependent.eval_substList` | `MorphDependent.lean` | `Quot.sound, propext` |
| 282 | `Morph.Dependent.eval_substList_binderFree` | `MorphDependent.lean` | `propext` |
| 283 | `Morph.Dependent.eval_weaken` | `MorphDependent.lean` | `Quot.sound, propext` |
| 284 | `Morph.Dependent.extSubst_compSubst` | `MorphDependent.lean` | `Quot.sound, propext` |
| 285 | `Morph.Dependent.extSubst_length` | `MorphDependent.lean` | `propext` |
| 286 | `Morph.Dependent.getElem?_delEnv` | `MorphDependent.lean` | `Quot.sound, propext` |
| 287 | `Morph.Dependent.getElem?_idCtx` | `MorphDependent.lean` | `propext` |
| 288 | `Morph.Dependent.has_type_unique` | `MorphDependent.lean` | `none` |
| 289 | `Morph.Dependent.idCtx_cons` | `MorphDependent.lean` | `none` |
| 290 | `Morph.Dependent.kind_fvList_eq_nil` | `MorphDependent.lean` | `propext` |
| 291 | `Morph.Dependent.kinded_codomain_substitution_is_constant` | `MorphDependent.lean` | `Quot.sound, propext` |
| 292 | `Morph.Dependent.lookupCtx_cons_succ` | `MorphDependent.lean` | `propext` |
| 293 | `Morph.Dependent.lookupCtx_cons_zero` | `MorphDependent.lean` | `propext` |
| 294 | `Morph.Dependent.lookupCtx_length_of_some` | `MorphDependent.lean` | `Quot.sound, propext` |
| 295 | `Morph.Dependent.lookupCtx_nil` | `MorphDependent.lean` | `propext` |
| 296 | `Morph.Dependent.obstructionF_has` | `MorphDependent.lean` | `propext` |
| 297 | `Morph.Dependent.obstructionP_has` | `MorphDependent.lean` | `propext` |
| 298 | `Morph.Dependent.pair_identity_obstruction` | `MorphDependent.lean` | `propext` |
| 299 | `Morph.Dependent.raiseFrom_compose` | `MorphDependent.lean` | `Quot.sound, propext` |
| 300 | `Morph.Dependent.raiseFrom_eval` | `MorphDependent.lean` | `Quot.sound, propext` |
| 301 | `Morph.Dependent.raiseFrom_raiseFrom` | `MorphDependent.lean` | `Quot.sound, propext` |
| 302 | `Morph.Dependent.raiseFrom_zero_raise` | `MorphDependent.lean` | `Quot.sound, propext` |
| 303 | `Morph.Dependent.raiseFrom_zero_zero` | `MorphDependent.lean` | `propext` |
| 304 | `Morph.Dependent.raise_one_app` | `MorphDependent.lean` | `propext` |
| 305 | `Morph.Dependent.raise_one_fst` | `MorphDependent.lean` | `propext` |
| 306 | `Morph.Dependent.raise_one_pair` | `MorphDependent.lean` | `propext` |
| 307 | `Morph.Dependent.raise_one_raise` | `MorphDependent.lean` | `Quot.sound, propext` |
| 308 | `Morph.Dependent.raise_one_snd` | `MorphDependent.lean` | `propext` |
| 309 | `Morph.Dependent.raise_zero` | `MorphDependent.lean` | `propext` |
| 310 | `Morph.Dependent.rescoringUniqueType_of_rigid` | `MorphDependent.lean` | `none` |
| 311 | `Morph.Dependent.rescoring_determinacy_of_rigid` | `MorphDependent.lean` | `none` |
| 312 | `Morph.Dependent.rescoring_determinacy_of_unique` | `MorphDependent.lean` | `none` |
| 313 | `Morph.Dependent.rescoring_instance_determinacy_false` | `MorphDependent.lean` | `propext` |
| 314 | `Morph.Dependent.rescoring_nested_deriv1` | `MorphDependent.lean` | `propext` |
| 315 | `Morph.Dependent.rescoring_nested_deriv2` | `MorphDependent.lean` | `propext` |
| 316 | `Morph.Dependent.rescoring_pair_deriv1` | `MorphDependent.lean` | `propext` |
| 317 | `Morph.Dependent.rescoring_pair_deriv2` | `MorphDependent.lean` | `propext` |
| 318 | `Morph.Dependent.rescoring_raise_one_p` | `MorphDependent.lean` | `propext` |
| 319 | `Morph.Dependent.rescoring_raise_one_u` | `MorphDependent.lean` | `propext` |
| 320 | `Morph.Dependent.rescoring_subst_u_at_u` | `MorphDependent.lean` | `propext` |
| 321 | `Morph.Dependent.rescoring_subst_u_at_var0` | `MorphDependent.lean` | `propext` |
| 322 | `Morph.Dependent.rescoring_subst_witnesspair_at_u` | `MorphDependent.lean` | `propext` |
| 323 | `Morph.Dependent.rescoring_types_differ` | `MorphDependent.lean` | `none` |
| 324 | `Morph.Dependent.rescoring_u_has` | `MorphDependent.lean` | `propext` |
| 325 | `Morph.Dependent.rescoring_uniqueness_failure` | `MorphDependent.lean` | `propext` |
| 326 | `Morph.Dependent.rescoring_var0_has` | `MorphDependent.lean` | `propext` |
| 327 | `Morph.Dependent.rescoring_var0_ne_u` | `MorphDependent.lean` | `none` |
| 328 | `Morph.Dependent.rigid_pair_determinacy_instance` | `MorphDependent.lean` | `none` |
| 329 | `Morph.Dependent.rigid_pair_inhabited` | `MorphDependent.lean` | `propext` |
| 330 | `Morph.Dependent.rigid_type_unique` | `MorphDependent.lean` | `none` |
| 331 | `Morph.Dependent.substCut_id_of_fv_below` | `MorphDependent.lean` | `propext` |
| 332 | `Morph.Dependent.substList_compSubst` | `MorphDependent.lean` | `Quot.sound, propext` |
| 333 | `Morph.Dependent.substList_extSubst_raise` | `MorphDependent.lean` | `Quot.sound, propext` |
| 334 | `Morph.Dependent.substList_idR` | `MorphDependent.lean` | `Quot.sound, propext` |
| 335 | `Morph.Dependent.substList_id_of_no_pair` | `MorphDependent.lean` | `Quot.sound, propext` |
| 336 | `Morph.Dependent.substList_id_ty` | `MorphDependent.lean` | `propext` |
| 337 | `Morph.Dependent.substList_raiseFrom_extSubstN` | `MorphDependent.lean` | `Quot.sound, propext` |
| 338 | `Morph.Dependent.substRaiseComm_binderFree` | `MorphDependent.lean` | `Quot.sound, propext` |
| 339 | `Morph.Dependent.subst_kind_eq_self` | `MorphDependent.lean` | `Quot.sound, propext` |
| 340 | `Morph.Dependent.unvalidated_context_allows_dependent_app` | `MorphDependent.lean` | `propext` |
| 341 | `Morph.Dependent.valEq_app_congr` | `MorphDependent.lean` | `propext` |
| 342 | `Morph.Dependent.valEq_beta_app_congr` | `MorphDependent.lean` | `propext` |
| 343 | `Morph.Dependent.valEq_beta_witness` | `MorphDependent.lean` | `propext` |
| 344 | `Morph.Dependent.valEq_fstPair_witness` | `MorphDependent.lean` | `propext` |
| 345 | `Morph.Dependent.valEq_fst_pair_congr` | `MorphDependent.lean` | `propext` |
| 346 | `Morph.Dependent.valEq_pair_eta_pair_headed` | `MorphDependent.lean` | `propext` |
| 347 | `Morph.Dependent.valEq_sndPair_witness` | `MorphDependent.lean` | `propext` |
| 348 | `Morph.Dependent.valEq_snd_pair_congr` | `MorphDependent.lean` | `propext` |
| 349 | `Morph.Dependent.varImg_compSubst` | `MorphDependent.lean` | `propext` |
| 350 | `Morph.Dependent.varImg_cons_succ` | `MorphDependent.lean` | `propext` |
| 351 | `Morph.Dependent.varImg_cons_zero` | `MorphDependent.lean` | `propext` |
| 352 | `Morph.Dependent.varImg_extSubstN` | `MorphDependent.lean` | `Quot.sound, propext` |
| 353 | `Morph.Dependent.varImg_map_raise` | `MorphDependent.lean` | `propext` |
| 354 | `Morph.DependentCore.appTy_substitution` | `MorphDependentCore.lean` | `none` |
| 355 | `Morph.DependentCore.app_substitution` | `MorphDependentCore.lean` | `none` |
| 356 | `Morph.DependentCore.application_type_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 357 | `Morph.DependentCore.castHEq` | `MorphDependentCore.lean` | `none` |
| 358 | `Morph.DependentCore.deBruijn_var_semantics` | `MorphDependentCore.lean` | `none` |
| 359 | `Morph.DependentCore.dependentApplicationCongruence` | `MorphDependentCore.lean` | `none` |
| 360 | `Morph.DependentCore.dependentApplicationHEqOfFamilyEq` | `MorphDependentCore.lean` | `none` |
| 361 | `Morph.DependentCore.dependentFunctionCast_apply` | `MorphDependentCore.lean` | `none` |
| 362 | `Morph.DependentCore.dependentFunctionsHEqOfFamilyEq` | `MorphDependentCore.lean` | `Quot.sound` |
| 363 | `Morph.DependentCore.dependentValueEnvironmentHEq` | `MorphDependentCore.lean` | `none` |
| 364 | `Morph.DependentCore.dependentValue_naturality` | `MorphDependentCore.lean` | `none` |
| 365 | `Morph.DependentCore.dependent_application_changes_result_type` | `MorphDependentCore.lean` | `none` |
| 366 | `Morph.DependentCore.dependent_successor_fin_application_evaluates_to_zero` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 367 | `Morph.DependentCore.dropNewestNatEnv_extend` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 368 | `Morph.DependentCore.eqMp_proof_irrel` | `MorphDependentCore.lean` | `none` |
| 369 | `Morph.DependentCore.eqMp_trans` | `MorphDependentCore.lean` | `none` |
| 370 | `Morph.DependentCore.evalNatExpr_renaming` | `MorphDependentCore.lean` | `Quot.sound` |
| 371 | `Morph.DependentCore.evalNatExpr_substitution` | `MorphDependentCore.lean` | `Quot.sound` |
| 372 | `Morph.DependentCore.evaluateDepTermSyntax_cast` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 373 | `Morph.DependentCore.evaluateDepTermSyntax_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 374 | `Morph.DependentCore.evaluateDepTermSyntax_substitution_heq` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 375 | `Morph.DependentCore.evaluateFiniteZero_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 376 | `Morph.DependentCore.evaluateNatExpressionLambda_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 377 | `Morph.DependentCore.extendNatEnv_zero` | `MorphDependentCore.lean` | `propext` |
| 378 | `Morph.DependentCore.finZero_transport` | `MorphDependentCore.lean` | `none` |
| 379 | `Morph.DependentCore.fin_three_ne_fin_zero` | `MorphDependentCore.lean` | `none` |
| 380 | `Morph.DependentCore.instantiate_lift_composition` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 381 | `Morph.DependentCore.instantiate_substitution_renaming` | `MorphDependentCore.lean` | `propext` |
| 382 | `Morph.DependentCore.interpretApplicationCodomain` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 383 | `Morph.DependentCore.interpretDepTypeSyntax_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 384 | `Morph.DependentCore.interpretDepType_lifted_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 385 | `Morph.DependentCore.interpretInstantiationNatSubstitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 386 | `Morph.DependentCore.interpretLiftedNatSubstitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 387 | `Morph.DependentCore.interpretNatType_substitution` | `MorphDependentCore.lean` | `Quot.sound` |
| 388 | `Morph.DependentCore.lam_substitution` | `MorphDependentCore.lean` | `none` |
| 389 | `Morph.DependentCore.liftNatSubstitution_composition` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 390 | `Morph.DependentCore.liftSub_composition` | `MorphDependentCore.lean` | `Quot.sound` |
| 391 | `Morph.DependentCore.liftSub_identity` | `MorphDependentCore.lean` | `Quot.sound` |
| 392 | `Morph.DependentCore.liftSub_preserves_bound_value` | `MorphDependentCore.lean` | `none` |
| 393 | `Morph.DependentCore.liftSub_renames_prefix` | `MorphDependentCore.lean` | `none` |
| 394 | `Morph.DependentCore.lookupNatEnv_renaming` | `MorphDependentCore.lean` | `none` |
| 395 | `Morph.DependentCore.nested_dependent_application_evaluates_to_zero` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 396 | `Morph.DependentCore.nested_dependent_application_substitution` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 397 | `Morph.DependentCore.no_term_in_fin_zero` | `MorphDependentCore.lean` | `none` |
| 398 | `Morph.DependentCore.piTy_substitution` | `MorphDependentCore.lean` | `none` |
| 399 | `Morph.DependentCore.renameNatEnv_succ_extend` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 400 | `Morph.DependentCore.renameTm_composition` | `MorphDependentCore.lean` | `none` |
| 401 | `Morph.DependentCore.renameTy_identity` | `MorphDependentCore.lean` | `none` |
| 402 | `Morph.DependentCore.stable_id_lookup_correspondence` | `MorphDependentCore.lean` | `propext` |
| 403 | `Morph.DependentCore.substDictionary_composition` | `MorphDependentCore.lean` | `none` |
| 404 | `Morph.DependentCore.substDictionary_tag` | `MorphDependentCore.lean` | `none` |
| 405 | `Morph.DependentCore.substTm_composition` | `MorphDependentCore.lean` | `none` |
| 406 | `Morph.DependentCore.substTm_identity` | `MorphDependentCore.lean` | `none` |
| 407 | `Morph.DependentCore.substTy_composition` | `MorphDependentCore.lean` | `none` |
| 408 | `Morph.DependentCore.substTy_identity` | `MorphDependentCore.lean` | `none` |
| 409 | `Morph.DependentCore.substituteDepType_composition` | `MorphDependentCore.lean` | `Quot.sound, propext` |
| 410 | `Morph.DependentCore.substituteNatExpr_composition` | `MorphDependentCore.lean` | `propext` |
| 411 | `Morph.DependentCore.substituteNatExpr_rename_succ` | `MorphDependentCore.lean` | `propext` |
| 412 | `Morph.DependentCore.substitute_fin_index_by_three` | `MorphDependentCore.lean` | `none` |
| 413 | `Morph.DependentCore.substitute_index_three` | `MorphDependentCore.lean` | `none` |
| 414 | `Morph.DependentCore.substitute_index_zero` | `MorphDependentCore.lean` | `none` |
| 415 | `Morph.DependentCore.weakenTm_substitution` | `MorphDependentCore.lean` | `none` |
| 416 | `Morph.DependentCore.weakenTy_substitution` | `MorphDependentCore.lean` | `none` |
| 417 | `Morph.DependentCore.weakening_is_substitution` | `MorphDependentCore.lean` | `none` |
| 418 | `Morph.DependentCore.joinSigma_splitSigma` | `MorphDependentExtension.lean` | `none` |
| 419 | `Morph.DependentCore.joinSubtype_splitSubtype` | `MorphDependentExtension.lean` | `none` |
| 420 | `Morph.DependentCore.pack_substitution` | `MorphDependentExtension.lean` | `none` |
| 421 | `Morph.DependentCore.pair_substitution` | `MorphDependentExtension.lean` | `none` |
| 422 | `Morph.DependentCore.sigma_roundtrip` | `MorphDependentExtension.lean` | `none` |
| 423 | `Morph.DependentCore.sigma_sections_equivalence` | `MorphDependentExtension.lean` | `none` |
| 424 | `Morph.DependentCore.sigma_substitution` | `MorphDependentExtension.lean` | `none` |
| 425 | `Morph.DependentCore.splitSigma_joinSigma` | `MorphDependentExtension.lean` | `none` |
| 426 | `Morph.DependentCore.splitSubtype_joinSubtype` | `MorphDependentExtension.lean` | `none` |
| 427 | `Morph.DependentCore.subtype_proof_irrelevance` | `MorphDependentExtension.lean` | `none` |
| 428 | `Morph.DependentCore.subtype_roundtrip` | `MorphDependentExtension.lean` | `none` |
| 429 | `Morph.DependentCore.subtype_sections_equivalence` | `MorphDependentExtension.lean` | `none` |
| 430 | `Morph.DependentCore.subtype_substitution` | `MorphDependentExtension.lean` | `none` |
| 431 | `Morph.DependentCore.Serialized.decodeNat_local_sound` | `MorphSerializedDependent.lean` | `propext` |
| 432 | `Morph.DependentCore.Serialized.decodeNat_resolver_correspondence` | `MorphSerializedDependent.lean` | `propext` |
| 433 | `Morph.DependentCore.Serialized.decodeNat_stable_id_correspondence` | `MorphSerializedDependent.lean` | `propext` |
| 434 | `Morph.DependentCore.Serialized.decodeTerm_semantic_substitution` | `MorphSerializedDependent.lean` | `Classical.choice, Quot.sound, propext` |
| 435 | `Morph.DependentCore.Serialized.decodeTerm_type_sound` | `MorphSerializedDependent.lean` | `Classical.choice, Quot.sound, propext` |
| 436 | `Morph.DependentCore.Serialized.extendStableIdScope_data_irrel` | `MorphSerializedDependent.lean` | `Quot.sound, propext` |
| 437 | `Morph.DependentCore.Serialized.reject_wrong_nat_dictionary` | `MorphSerializedDependent.lean` | `Classical.choice, Quot.sound, propext` |
| 438 | `Morph.DependentCore.Serialized.reject_wrong_universe` | `MorphSerializedDependent.lean` | `Classical.choice, Quot.sound, propext` |
| 439 | `Morph.DependentCore.Serialized.stable_scope_identities_injective` | `MorphSerializedDependent.lean` | `none` |
| 440 | `Morph.DependentCore.Serialized.Wire.certificate_binds_checked_pipeline` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 441 | `Morph.DependentCore.Serialized.Wire.certificate_binds_original` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 442 | `Morph.DependentCore.Serialized.Wire.certificate_source_semantics` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 443 | `Morph.DependentCore.Serialized.Wire.decodeNat_erasure` | `MorphSerializedWire.lean` | `Quot.sound, propext` |
| 444 | `Morph.DependentCore.Serialized.Wire.decodeNat_source_semantics` | `MorphSerializedWire.lean` | `Quot.sound, propext` |
| 445 | `Morph.DependentCore.Serialized.Wire.decodePositive_erasure` | `MorphSerializedWire.lean` | `Quot.sound, propext` |
| 446 | `Morph.DependentCore.Serialized.Wire.decodeTerm_application_shape` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 447 | `Morph.DependentCore.Serialized.Wire.dependent_proof_invariance` | `MorphSerializedWire.lean` | `none` |
| 448 | `Morph.DependentCore.Serialized.Wire.finZero_proof_replacement` | `MorphSerializedWire.lean` | `none` |
| 449 | `Morph.DependentCore.Serialized.Wire.interpretSerializedNat_eq_eval` | `MorphSerializedWire.lean` | `none` |
| 450 | `Morph.DependentCore.Serialized.Wire.interpretSerializedSource_application_congr` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 451 | `Morph.DependentCore.Serialized.Wire.interpretSerializedSource_finZero_of_accepted` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 452 | `Morph.DependentCore.Serialized.Wire.interpretSerializedSource_lambda_congr` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 453 | `Morph.DependentCore.Serialized.Wire.interpretSerializedSource_natural_of_accepted` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 454 | `Morph.DependentCore.Serialized.Wire.interpretSerializedSource_of_accepted` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 455 | `Morph.DependentCore.Serialized.Wire.parsed_input_binds_original` | `MorphSerializedWire.lean` | `Classical.choice, Quot.sound, propext` |
| 456 | `Morph.DependentCore.Serialized.Wire.proof_parameter_invariance` | `MorphSerializedWire.lean` | `none` |
| 457 | `Morph.DependentCore.Serialized.Wire.certificate_nat_sound` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 458 | `Morph.DependentCore.Serialized.Wire.certifyClosedNat_complete` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 459 | `Morph.DependentCore.Serialized.Wire.compileNatNode_complete` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 460 | `Morph.DependentCore.Serialized.Wire.compileNatNode_sound` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 461 | `Morph.DependentCore.Serialized.Wire.decodeNat_encode` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 462 | `Morph.DependentCore.Serialized.Wire.decodeNat_preserves_uses` | `MorphNatWireRoundtrip.lean` | `Quot.sound, propext` |
| 463 | `Morph.DependentCore.Serialized.Wire.natWireDepth_pos` | `MorphNatWireRoundtrip.lean` | `propext` |
| 464 | `Morph.DependentCore.Serialized.Wire.sourceNat_roundtrip` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 465 | `Morph.DependentCore.Serialized.Wire.targetNat_roundtrip` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 466 | `Morph.DependentCore.Serialized.Wire.wireNatToSyntax_encode` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
| 467 | `Morph.DependentCore.Serialized.Wire.wireTermToSyntax_encodeNat` | `MorphNatWireRoundtrip.lean` | `Classical.choice, Quot.sound, propext` |
