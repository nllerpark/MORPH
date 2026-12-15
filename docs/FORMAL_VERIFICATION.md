# Formal Verification and Theorem Inventory

MORPH's Lean 4 formal library (`lean_lib Morphed` in `lakefile.lean`) contains
**23 Lean modules** and **318 machine-checked top-level `theorem` declarations**
(`0` `lemma` declarations) verified under `lean-toolchain`
(`leanprover/lean4:v4.36.0`).

- **Allowed transitive axioms**: `propext`, `Classical.choice`, `Quot.sound` only.
- **Forbidden constructs**: `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0`
  `unsafe`, `0` `implemented_by` (enforced by `scripts/audit_axioms.py`).
- **Per-declaration axiom ledger**: see [AXIOM_AUDIT.md](AXIOM_AUDIT.md).

---

## 1. Module Inventory (`23` Modules, `318` Theorems)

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
| | `MorphSerializedWire.lean` | 14 | `certificate_binds_checked_pipeline`, `decodeNat_source_semantics`, `interpretSerializedSource_of_accepted`, **`certificate_source_semantics`** |

---

## 2. Production Call-Path Correspondence

- **Directly invoked by production Python**:
  - `MorphSerializedWire.certifyClosedWireWithBinding` (backed by
    `certificate_source_semantics`) is invoked by
    `MorphReverseCompiler.decompile_extracted` via
    `src/morph/reverse/dependent_nat_bridge.py` (`certify_serialized_wire_in_lean`)
    on closed `Nat`/`Fin`/`Pi` declarations.
  - `MorphRuntime.lean` lemmas are imported by emitted `lean-core` proofs.
- **Abstract formal specifications validated by implementation tests**:
  - Modules such as `MorphMetatheory.lean`, `MorphScheduling.lean`,
    `MorphDiscourse.lean`, `MorphReverseSemantics.lean`, and
    `MorphRepComplexity.lean` prove properties of their stated abstract models;
    the Python compiler/decompiler implementations are verified against those
    contracts via `353` deterministic unit/integration/adversarial tests
    (`tests/test_*.py`), not via a mechanized Python-to-Lean refinement proof.

---

## 3. Reproduction Commands

```sh
lake build Morphed
python3 scripts/audit_axioms.py
python3 -m unittest discover -s tests -p 'test_*.py'
```
