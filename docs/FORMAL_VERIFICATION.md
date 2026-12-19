# Formal Verification and Theorem Inventory

MORPH's Lean 4 formal library (`lean_lib Morphed` in `lakefile.lean`) contains
**32 Lean modules** and **467 audited top-level `theorem` declarations**
(`0` `lemma` declarations) verified under `lean-toolchain`
(`leanprover/lean4:v4.36.0`).

- **Allowed transitive axioms**: `propext`, `Classical.choice`, `Quot.sound` only.
- **Forbidden constructs**: `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0`
  `unsafe`, `0` `implemented_by` (enforced by `scripts/audit_axioms.py`).
- **Per-declaration axiom ledger**: see [AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md)
  (latest `467/467` audit; prior ledgers preserved at [AXIOM_AUDIT_20261219_raw_source.md](AXIOM_AUDIT_20261219_raw_source.md),
  [AXIOM_AUDIT_20261219.md](AXIOM_AUDIT_20261219.md), and [AXIOM_AUDIT.md](AXIOM_AUDIT.md))
  and the component-by-component [Proof & Gap Ledger](FORMAL_PROOF_AND_GAP_LEDGER.md).

---

## 1. Module Inventory (`32` Modules, `467` Audited Theorems)

| Area | Module (`src/lean/`) | Theorems | Key Verified Theorems |
|---|---|---:|---|
| **Core & Integrity** | `Morphed.lean` | 1 | `Morphed.eval_int` |
| | `SemanticIntegrity.lean` | 2 | `tr_preserves_eval`, `tr_preserves_type` |
| | `RepresentationBoundary.lean` | 2 | `preserves_comp`, `representation_boundary_integrity` |
| | `MorphRuntime.lean` | 29 | `Morph.am_gm_two`, `Morph.sq_nonneg`, `Morph.gauss_sum_nat`, `Morph.Mat2.det_mul`, `Morph.Mat2.trace_mul_comm` |
| **Forward Metatheory & Certificates** | `MorphMetatheory.lean` | 17 | `morphed_type_soundness`, `statement_preservation`, `frontend_independence`, `validBlock_sound`, `scoped_case_split_sound`, `scope_weakening`, `TelescopeBridge.substituteDomains_preserves_identity_traces` |
| | `MorphCertValidator.lean` | 7 | `validateExprCert_sound`, `validatePropCert_sound`, `validateStmtCert_sound`, `validateTyCert_sound` |
| | `MorphArithmetic.lean` | 7 | `normal_form_chain_sound`, `difference_certificate_{eq,ne,lt,le,gt,ge}` |
| | `MorphMatrixCert.lean` | 16 | `validateMatExprCert_sound`, `validateMatPropCert_sound`, `validateMatStmtCert_sound`, `mat2OfMx4_{mxAdd,mxSub,mxMul,mxTranspose,mxTrace,mxDet}` |
| **Scheduling, Linguistics & Information** | `MorphScheduling.lean` | 15 | `exists_admissible_schedule`, `global_scheduling_invariance`, `scoped_block_scheduling_invariance`, `connected_by_independent_swaps` |
| | `MorphLambek.lean` | 7 | `compile_preserves_id`, `compositionality_ldiv`, `compositionality_rdiv`, `grammatical_not_logically_valid` |
| | `MorphDiscourse.lean` | 8 | `emptyDRS_wf`, `introAssumption_preserves_wf`, `discharged_hyp_inaccessible`, `transduceProp_preserves_denotation` |
| | `MorphInformation.lean` | 6 | `det_preservation_implies_zero_risk_loss`, `sufficiency_not_logical_validity`, `zero_distortion_cardinality_bound`, `mdl_amortized_dominance` |
| | `MorphRepComplexity.lean` | 7 | `dag_sharing_sound`, `certified_representation_transfer`, `complexity_transfer_lower_bound`, `context_pressure_scheduling_reduction` |
| **Reverse, Compression & Bidirectional** | `MorphReverseSemantics.lean` | 5 | `decodeLeanExpr_sound`, `decode_encode_expr`, `reverse_statement_soundness`, `forward_reverse_semantic_stability`, `unsupported_never_approximated` |
| | `MorphProofDecompilation.lean` | 4 | `proof_decompilation_soundness`, `compositional_decompilation`, `decompile_scope_preservation`, `recompileND_sound` |
| | `MorphSemanticGeneration.lean` | 4 | `semantic_generation_soundness`, `parse_genDiscourseProof`, `discourse_non_uniqueness` |
| | `MorphExpositionCompression.lean` | 4 | `elimUnused_sound`, `elimUnusedSteps_length_le`, `eqChain_compression_sound`, `shortest_not_clearest_tradeoff` |
| | `MorphBidirectional.lean` | 6 | `roundTripProp_semEquiv`, `quotient_roundtrip_id`, `reverse_forward_verification`, `statistical_sufficiency_not_proof_validity` |
| | `MorphJustification.lean` | 3 | `sos_chain_inference_preserving`, `chain_premises_kernel_discharged`, `loose_fragment_not_inferential` |
| **Dependent Core & Serialized Wire** | `MorphDependent.lean` | 81 | `eval_substList`, `substList_compSubst`, `valEq_beta_app_congr`, `pair_identity_obstruction`, `rescoring_uniqueness_failure` |
| | `MorphDependentCore.lean` | 64 | `substTy_identity`, `substTm_identity`, `substTy_composition`, `substTm_composition`, `evaluateDepTermSyntax_substitution`, `dependent_application_changes_result_type`, `no_term_in_fin_zero` |
| | `MorphSerializedDependent.lean` | 9 | `stable_scope_identities_injective`, `decodeNat_stable_id_correspondence`, `decodeTerm_type_sound`, `decodeTerm_semantic_substitution`, `reject_wrong_nat_dictionary`, `reject_wrong_universe` |
| | `MorphSerializedWire.lean` | 17 | `certificate_binds_checked_pipeline`, `decodeNat_source_semantics`, `interpretSerializedSource_of_accepted`, **`certificate_source_semantics`**, `compileNatNode_sound`, `certificate_nat_sound` |
| **Theory-First Extensions & Audit** | `MorphScopedLogic.lean` | 11 | `base_sequent_derivability_iff`, `conservative_roundtrip`, `extension_roundtrip`, `embed_preserves_variable_trace` |
| | `MorphDependentExtension.lean` | 13 | `sigma_sections_equivalence`, `joinSigma_splitSigma`, `splitSigma_joinSigma`, `subtype_sections_equivalence`, `subtype_proof_irrelevance` |
| | `MorphNatWireRoundtrip.lean` | 13 | `compileNatNode_complete`, `certifyClosedNat_complete`, `targetNat_roundtrip`, `sourceNat_roundtrip`, `decodeNat_preserves_uses` |
| | `MorphIndependentAudit.lean` | 7 | `prop_semantics_collapses_projections`, `type_semantics_distinguishes_projections`, `compile_embed`, `embed_observational_iff` |
| **Executable Fragment & Certificate Boundary** | `MorphExecutableRefinement.lean` | 43 | `normalizeRel_preserves_semantics`, `parseTexExpr_abs_diff_sound`, `parseTexExpr_rejects_{empty,unclosed,nested_raw,adjacent,post_operand}_bar`, `freshSinceName_not_mem`, `desugarSteps_preserves_proof_semantics`, `checkCoreTheorem_sound`, `python_pipeline_sound`, `tex_pipeline_sound`, `discourse_pipeline_sound`, `certificate_boundary_sound`, `drifted_statement_cert_not_sound` |
| | `MorphForwardWire.lean` | 12 | `certifyDecodedWire_checks_exact_core`, `certifyDecodedWire_preserves_source_statement`, `certifyForwardWire_checks_exact_core`, `certifyForwardWire_preserves_source_statement`, **`certifyForwardWire_sound`**, `nonvacuous_decoded_{python_scoped_imp,tex_t43_anon_since,tex_abs_nonneg,discourse_mp}`, `certifyDecodedWire_rejects_{unsupported_real_type,unknown_frontend,false_neg02}` |
| | `MorphRawSourceParser.lean` | 15 | `certifyRawSource_binds_parsed_source`, `certifyRawSource_preserves_parsed_statement`, **`certifyRawSource_sound`**, `lexTexRawChars_{abs_diff_sound,encode_roundtrip_abs_diff,lvert_nested_sound}`, `lexTexRawChars_rejects_{ambiguous_nested_bar,float_literal,unknown_macro,implicit_product}`, `certifyRawSource_rejects_raw_unknown_frontend` |
| | `MorphSymbolicRoundtrip.lean` | 21 | **`parseCanonicalSource_encodeCanonicalSource`** (universal `∀ w, CanonicalWireWF w → ...`), `parseCanonExpr_encodeCanonExpr_append`, `parseCanonProp_encodeCanonProp_append`, `parseItemList_encodeItemList_append`, `certifyCanonicalSource_sound`, `certifyCanonicalSource_encode_ok`, `nonvacuous_wf_{python_scoped_imp,tex_abs_nonneg,discourse_mp}` |
| | `MorphNatArithmetic.lean` | 13 | `natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, `natSub_differs_from_intSub`, `checkNatTheorem_sound`, **`certifyRawNatSource_sound`**, `nonvacuous_nat_{trunc_sub_zero,sub_add_cancel}`, `adversarial_nat_rejects_unguarded_sub_cancel`, `sampleNatFalseUnguardedCancel_semantically_false` |

---

## 2. Production Call-Path Correspondence

- **Directly invoked by production Python**:
  - `Morph.RawSource.certifyRawSourceToJson` (backed by
    `certifyRawSource_sound`, `certifyRawSource_binds_parsed_source`, and
    `certifyRawSource_preserves_parsed_statement`) is invoked by
    `MorphCompiler.compile_and_verify` via
    `src/morph/passes/lean_translation_bridge.py` directly on the **exact
    unmodified raw `proof_source` string** (zero Python serializer in the
    certified forward trust boundary), replacing unverified Python
    lowering/emission for inputs in the certified `Int`/`Prop` fragment
    (`translation_boundary = "verified_lean_executable"`) before independent
    Lean 4 kernel verification.
  - `Morph.NatArith.certifyRawNatSourceToJson` (backed by
    `certifyRawNatSource_sound`, `natSub_truncates_when_le`, and
    `natSub_add_cancel_of_ge`) is invoked by `MorphCompiler.compile_and_verify`
    directly on raw `\mathbb{N}` TeX source for certified `Nat` truncated-subtraction
    theorems (`translation_boundary = "verified_lean_executable"`).
  - `MorphSerializedWire.certifyClosedWireWithBinding` (backed by
    `certificate_source_semantics`) is invoked by
    `MorphReverseCompiler.decompile_extracted` via
    `src/morph/reverse/dependent_nat_bridge.py` (`certify_serialized_wire_in_lean`)
    on closed `Nat`/`Fin`/`Pi` declarations.
  - `MorphRuntime.lean` lemmas are imported by emitted `lean-core` proofs.
- **Abstract formal specifications validated by implementation tests**:
  - `MorphSymbolicRoundtrip.lean` (`parseCanonicalSource_encodeCanonicalSource`
    over `CanonicalWireWF`) is a formally verified canonical codec and is
    **explicitly NOT wired into production `MorphCompiler`**; do not conflate it
    with the production raw-source parsers (`MorphRawSourceParser`,
    `MorphNatArithmetic`) listed above.
  - Modules such as `MorphMetatheory.lean`, `MorphScheduling.lean`,
    `MorphDiscourse.lean`, `MorphReverseSemantics.lean`,
    `MorphRepComplexity.lean`, `MorphScopedLogic.lean`, and
    `MorphDependentExtension.lean` prove properties of their stated abstract
    models; outside the production Lean executables above, the Python
    compiler/decompiler implementations are checked via `422` deterministic
    unit/integration/differential tests (`422/422` passed, `0` failed, `0`
    skipped with `PYTHONPATH=src MORPH_LEAN_WORKSPACE=/private/tmp/morph-mathlib-isolated`),
    not via a mechanized Python-to-Lean refinement proof. See
    [FORMAL_PROOF_AND_GAP_LEDGER.md](FORMAL_PROOF_AND_GAP_LEDGER.md).
  - `MorphIndependentAudit.lean` is preserved as an explicit formal audit
    module demonstrating that `Prop`-valued proof irrelevance collapses distinct
    projections whereas `Type`-valued `ObservationalEq` distinguishes them and
    preserves faithfulness of `embed`.

---

## 3. Reproduction Commands

```sh
lake build Morphed
python3 scripts/audit_axioms.py
PYTHONPATH=src python3 -m unittest discover -s tests -p 'test_*.py'
```
