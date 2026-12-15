# MORPH Theoretical Foundations

This document synthesizes the mathematical foundations of MORPH across its
forward compiler, reverse decompiler, certified translation validators,
dependent-type core, and exposition pipeline. Every claim explicitly separates
**machine-checked Lean 4 theorems**, **implemented Python checks**, **empirical
evidence**, and **open obligations**.

---

## 1. Epistemic Discipline and Separation of Concerns

MORPH enforces a strict separation between **untrusted authoring/generation**
(human proof sketches or local language-model drafts) and **kernel-checked
mathematical truth** (Lean 4's kernel under a pinned toolchain and allowed
standard foundations `[propext, Classical.choice, Quot.sound]`).

- **Syntax acceptance is not proof validity**: parsing a Python, discourse, or
  TeX source establishes only syntactic well-formedness within a documented
  fragment.
- **Proof replay is not independent proof synthesis**: replaying an extracted
  Lean proof term through `kernel_certificate.reconstruct_and_kernel_check`
  certifies statement preservation and clean axioms for an existing proof; it
  does not synthesize a new proof.
- **Model theorems vs. implementation tests**: MORPH's Lean 4 metatheory proves
  properties of explicitly modeled formal fragments (`23` modules, `318`
  machine-checked top-level `theorem` declarations; `0` `lemma`, `0` `sorry`,
  `0` custom axioms). Python parser, decoder, and emitter paths outside
  those fragments are tested adversarially rather than covered by a universal
  end-to-end refinement theorem.

### Prior Foundational Theory vs. Original MORPH Contributions

| Area | Prior Foundational Theory | Original MORPH Contribution |
|---|---|---|
| **Proofs-as-programs & categorial syntax** | Curry–Howard correspondence (Howard 1980), Lambek calculus (Lambek 1958; Lambek & Scott 1986), de Bruijn indices (de Bruijn 1972) | Unified multi-frontend mathematical AST/IR (`Python`/`Discourse`/`TeX`) with mechanized `MorphMetatheory.lean` and `MorphLambek.lean` soundness models. |
| **Attribute grammars & discourse semantics** | Attribute grammars (Knuth 1968), Discourse Representation Theory (Kamp 1981; Kamp & Reyle 1993) | Controlled mathematical discourse DRS well-formedness & discharge invariants (`MorphDiscourse.lean`) coupled to proof-step dependency graphs. |
| **Translation validation & certificates** | Translation validation (Pnueli, Siegel & Singerman 1998) | Machine-checked expression/statement/arithmetic/matrix certificate validators (`MorphCertValidator.lean`, `MorphArithmetic.lean`, `MorphMatrixCert.lean`) and fail-closed Python hazard gates. |
| **Bidirectional transformations & compression** | Bidirectional lenses (Foster et al. 2007), Minimum Description Length (Rissanen 1978) | Bidirectional Lean-to-exposition decompilation (`MorphReverseSemantics.lean`, `MorphBidirectional.lean`), scope-preserving exposition compression (`MorphExpositionCompression.lean`), and scope-safe bounded DAG sharing (`kernel_certificate.py`). |
| **Dependent type checking & wire boundary** | Lean 4 kernel & dependent type theory (de Moura & Ullrich 2021) | Intrinsically typed `Nat`/`Fin`/`Pi` core (`MorphDependentCore.lean`), rescoring obstruction theorems (`MorphDependent.lean`), and canonical JSON wire source-semantics certification (`MorphSerializedWire.lean`, `certificate_source_semantics`) wired into `MorphReverseCompiler`. |

---

## 2. Categorical and Compositional Semantics (Curry–Howard–Lambek)

MORPH's intermediate representation (`TheoremAST` and typed SSA proof IR in
`src/morph/ast_nodes.py`, `src/morph/ir.py`, `src/morph/types.py`) models
propositions as types and proof steps as scoped terms in a dependency-tracked
context.

- **Proved Lean theorems**:
  - `Morph.Metatheory.morphed_type_soundness` (`MorphMetatheory.lean`): well-typed
    IR expressions evaluate soundly in the modeled domain.
  - `Morph.Metatheory.statement_preservation` and `Morph.Metatheory.frontend_independence`
    (`MorphMetatheory.lean`): equivalent statements parsed from distinct frontends
    normalize to identical target propositions in the modeled fragment.
  - `Morph.Metatheory.validBlock_sound`, `Morph.Metatheory.scoped_case_split_sound`,
    and `Morph.Metatheory.scope_weakening` (`MorphMetatheory.lean`): scoped proof
    blocks and case-split branches preserve soundness and cannot leak discharged
    local hypotheses.
  - `Morph.Linguistics.compile_preserves_id`, `Morph.Linguistics.sem_comp_assoc`,
    `Morph.Linguistics.compositionality_ldiv`, `Morph.Linguistics.compositionality_rdiv`,
    and `Morph.Linguistics.grammatical_not_logically_valid` (`MorphLambek.lean`):
    compositional Lambek-style categorial interpretation preserves identity and
    associativity, while proving that grammaticality does not imply logical validity.
- **Implemented Python checks**: `src/morph/passes/typecheck.py`,
  `src/morph/semantics/tree_transducer.py` (alpha-invariant De Bruijn statement
  transduction), and `src/morph/passes/independent_oracle.py` (statement-equivalence
  verification).

---

## 3. Attribute Grammars, Scoped Binding, and Discourse Representation (DRT)

Controlled mathematical discourse and TeX proof lines are checked against
lexical scope, binder freshness, and Discourse Representation Structure (DRS)
accessibility rules (`src/morph/semantics/attribute_constraints.py`,
`src/morph/linguistics/discourse_context.py`).

- **Proved Lean theorems**:
  - `Morph.Discourse.emptyDRS_wf`, `Morph.Discourse.introEntity_preserves_wf`,
    `Morph.Discourse.introAssumption_preserves_wf`,
    `Morph.Discourse.deriveEstablished_preserves_wf`, and
    `Morph.Discourse.discharged_hyp_inaccessible` (`MorphDiscourse.lean`):
    DRS transitions preserve well-formedness and enforce that discharged
    assumptions are inaccessible outside their scope.
  - `Morph.Discourse.attr_div_sound` (`MorphDiscourse.lean`): attribute
    constraint checking for division side conditions.
  - `Morph.Discourse.transduceExpr_preserves_denotation` and
    `Morph.Discourse.transduceProp_preserves_denotation` (`MorphDiscourse.lean`):
    tree transduction preserves denotational semantics in the modeled fragment.
- **Implemented Python checks**: capture-avoiding named substitution
  (`src/morph/semantics/substitution.py`), scope/binder checks in
  `python_frontend.py`, `discourse_frontend.py`, and `tex_frontend.py`.

---

## 4. Information Theory, Representation Complexity, and Proof Compression

MORPH models proof representations through deterministic sufficiency,
minimum-description-length (MDL) tradeoffs, scheduling invariance, and
scope-preserving exposition compression.

- **Proved Lean theorems**:
  - `Morph.Information.det_preservation_implies_zero_risk_loss`,
    `Morph.Information.sufficiency_not_logical_validity`,
    `Morph.Information.zero_distortion_cardinality_bound`,
    `Morph.Information.mdl_amortized_dominance`, and
    `Morph.Information.mdl_overhead_counterexample` (`MorphInformation.lean`):
    deterministic preservation avoids decision-risk loss; statistical sufficiency
    is explicitly separated from logical proof validity.
  - `Morph.Complexity.dag_sharing_sound`,
    `Morph.Complexity.certified_representation_transfer`,
    `Morph.Complexity.complexity_transfer_lower_bound`,
    `Morph.Complexity.context_pressure_scheduling_reduction`, and
    `Morph.Complexity.admin_transfer_and_separation` (`MorphRepComplexity.lean`):
    formalizes DAG sharing soundness and representation-complexity transfer bounds.
  - `Morph.Scheduling.exists_admissible_schedule`,
    `Morph.Scheduling.global_scheduling_invariance`,
    `Morph.Scheduling.scoped_block_scheduling_invariance`, and
    `Morph.Scheduling.connected_by_independent_swaps` (`MorphScheduling.lean`):
    topological rescheduling of independent proof steps preserves validity.
  - `Morph.ExpComp.elimUnused_sound`, `Morph.ExpComp.elimUnusedSteps_length_le`,
    `Morph.ExpComp.eqChain_compression_sound`, and
    `Morph.ExpComp.shortest_not_clearest_tradeoff` (`MorphExpositionCompression.lean`):
    unused-step elimination and equality-chain compression preserve soundness while
    noting that shortest proofs are not necessarily clearest.
- **Implemented Python checks**: `src/morph/passes/dependency.py`,
  `src/morph/passes/context_pressure_scheduling.py`,
  `src/morph/information/semantic_compression.py`,
  `src/morph/exposition/proof_compression.py`, and bounded DAG extraction/sharing
  in `src/morph/reverse/lean_environment.py` and `src/morph/reverse/kernel_certificate.py`.

---

## 5. Bidirectional Transformations, Reverse Semantics, and Round-Trip Justification

MORPH's reverse pipeline (`src/morph/reverse/reverse_pipeline.py`) deterministically
extracts elaborated `Lean.Environment` declarations, decodes expressions and proof
terms into shared MORPH IR, generates controlled discourse/TeX/Markdown exposition,
and optionally performs kernel-checked round-trip verification.

- **Proved Lean theorems**:
  - `Morph.Reverse.decodeLeanExpr_sound`, `Morph.Reverse.decode_encode_expr`,
    `Morph.Reverse.reverse_statement_soundness`,
    `Morph.Reverse.forward_reverse_semantic_stability`, and
    `Morph.Reverse.unsupported_never_approximated` (`MorphReverseSemantics.lean`):
    soundness of reverse expression decoding and fail-closed refusal to
    approximate unsupported syntax.
  - `Morph.Decomp.proof_decompilation_soundness`,
    `Morph.Decomp.compositional_decompilation`,
    `Morph.Decomp.decompile_scope_preservation`, and
    `Morph.Decomp.recompileND_sound` (`MorphProofDecompilation.lean`):
    scope-preserving decompilation of natural-deduction proof trees.
  - `Morph.SemGen.semantic_generation_soundness`,
    `Morph.SemGen.parse_genDiscourseProof`, and
    `Morph.SemGen.discourse_non_uniqueness` (`MorphSemanticGeneration.lean`):
    generated controlled discourse re-parses to equivalent semantics.
  - `Morph.Bidirectional.roundTripProp_semEquiv`,
    `Morph.Bidirectional.quotient_roundtrip_id`,
    `Morph.Bidirectional.reverse_forward_verification`,
    `Morph.Bidirectional.forward_non_injective_info_loss`, and
    `Morph.Bidirectional.statistical_sufficiency_not_proof_validity`
    (`MorphBidirectional.lean`).
  - `Morph.Just.sos_chain_inference_preserving`,
    `Morph.Just.chain_premises_kernel_discharged`, and
    `Morph.Just.loose_fragment_not_inferential` (`MorphJustification.lean`).
  - `tr_preserves_eval`, `tr_preserves_type` (`SemanticIntegrity.lean`),
    `representation_boundary_integrity`, `preserves_comp`
    (`RepresentationBoundary.lean`).

---

## 6. Exact Arithmetic, Matrix, and Translation Certificates

- **Proved Lean theorems**:
  - `Morph.Cert.validateExprCert_sound`, `Morph.Cert.validatePropCert_sound`,
    `Morph.Cert.validateStmtCert_sound`, `Morph.Cert.validateTyCert_sound`
    (`MorphCertValidator.lean`): soundness of translation-certificate validation.
  - `Morph.Arithmetic.normal_form_chain_sound` and
    `Morph.Arithmetic.difference_certificate_{eq,ne,lt,le,gt,ge}`
    (`MorphArithmetic.lean`): soundness of ring normal-form chains and linear
    difference certificates.
  - `Morph.MatCert.validateMatExprCert_sound`,
    `Morph.MatCert.validateMatPropCert_sound`,
    `Morph.MatCert.validateMatStmtCert_sound`,
    `Morph.MatCert.validateScalExprCert_sound`, and `Morph.MatCert.mat2OfMx4_*`
    (`MorphMatrixCert.lean`): exact `2×2` matrix certificate semantics.
- **Implemented Python checks**: `src/morph/passes/cert_builder.py`,
  `src/morph/reverse/certificate_decoder.py`, and fail-closed certification
  hazard gates (`_has_certification_fragment_hazard` in `reverse_pipeline.py`)
  that retain hazards on `Nat.card`, `Fintype.card`, `TensorProduct.tmul`,
  `LinearMap.rTensor`, and uninterpreted syntax until discharged by exact
  isolated Lean kernel replay (`kernel_certificate.reconstruct_and_kernel_check`).

---

## 7. Dependent Nat/Fin/Pi Substitution and Serialized Wire Preservation

MORPH's newest formal development models intrinsically typed dependent types
(`Nat`, `Fin e`, dependent `Π`-types, `λ`, application) and proves semantic
preservation across a strict canonical JSON wire boundary.

- **Proved Lean theorems**:
  - **Dependent substitution obstruction & rigid core** (`MorphDependent.lean`,
    `81` theorems): proves `eval_substList`, `substList_compSubst`,
    `valEq_beta_app_congr`, `pair_identity_obstruction`, and
    `rescoring_uniqueness_failure`, establishing exact boundaries where naive
    untyped rescoring fails.
  - **Intrinsically typed Nat/Fin/Pi core** (`MorphDependentCore.lean`, `64`
    theorems): proves `substTy_identity`, `substTm_identity`, `substTy_composition`,
    `substTm_composition`, `evaluateDepTermSyntax_substitution`,
    `interpretDepTypeSyntax_substitution`, `dependentApplicationCongruence`,
    `dependent_application_changes_result_type`, and `no_term_in_fin_zero`.
  - **Checked serialized dependent fragment** (`MorphSerializedDependent.lean`,
    `9` theorems): proves `stable_scope_identities_injective`,
    `decodeNat_stable_id_correspondence`, `decodeNat_local_sound`,
    `decodeTerm_type_sound`, `decodeTerm_semantic_substitution`,
    `reject_wrong_nat_dictionary`, and `reject_wrong_universe`.
  - **Canonical wire parser & source semantics** (`MorphSerializedWire.lean`,
    `14` theorems): proves `parsed_input_binds_original`,
    `certificate_binds_checked_pipeline`, `decodeNat_source_semantics`,
    `interpretSerializedSource_of_accepted`, and **`certificate_source_semantics`**,
    covering closed `Nat` literals (including Lean-elaborated nonzero
    `OfNat.ofNat.{0} Nat k (instOfNatNat k)`), `Nat.succ`, `Nat.add`,
    Lean-elaborated `HAdd.hAdd.{0,0,0} Nat Nat Nat (instHAdd.{0} Nat instAddNat)`,
    `Nat`-domain lambdas/applications, and `Fin.mk` zero witnesses with matching
    `Nat.succ_pos` positivity evidence.
- **Production integration**: `MorphReverseCompiler.decompile_extracted` calls
  `dependent_nat_bridge.extract_closed_syntax_node` and
  `dependent_nat_bridge.certify_serialized_wire_in_lean`, invoking Lean's
  `MorphSerializedWire.certifyClosedWireWithBinding` and recording a fail-closed
  `serialized_wire_certificate` receipt (with isolated ablation toggle
  `enable_serialized_wire_cert`).

---

## 8. Open Obligations

1. **No universal Python-to-Lean refinement theorem**: Lean theorems cover their
   explicitly stated formal fragments (`MorphSerializedWire`, `MorphDependentCore`,
   etc.). Arbitrary Python parser/decoder/emitter code outside those fragments
   remains verified by adversarial and regression test suites, not a universal
   mechanized proof.
2. **Compound proof-term abstraction in serialized wire**: Lean 4 automatically
   abstracts compound `Nat.succ_pos (...)` proof terms inside `def` bodies into
   auxiliary `._proof_1` constants; `MorphSerializedWire` intentionally fails
   closed on unexpanded auxiliary proof constants rather than performing
   unchecked unfolding.
3. **General dependent/higher-structure forward frontends**: MORPH's documented
   Python, Discourse, and TeX forward frontends cover scalar arithmetic,
   ordered fields, propositional logic, and selected algebraic constructions
   (`14/140` common-support cases across all 5 arms on the general 140-case
   suite). Polymorphic rings/groups, general matrices, topology, and higher-order
   dependent types remain outside the forward frontends and are marked
   unsupported/unprobed honestly.
4. **Independent held-out benchmark evaluation**: The internally frozen 140-case
   general suite (`externally_sourced_unestablished_independence`) is sourced
   from external textbook/course topic families without proof leakage, but
   independence from LLM pretraining data cannot be established and is not claimed.

---

## 9. Foundational References

- **de Bruijn, N. G. (1972).** Lambda calculus notation with nameless dummies, a tool for automatic formula manipulation, with application to the Church–Rosser theorem. *Indagationes Mathematicae*, 75(5), 381–392.
- **de Moura, L., & Ullrich, S. (2021).** The Lean 4 theorem prover and programming language. *CADE-28*, LNCS 12699, 625–635.
- **Foster, J. N., Greenwald, M. B., Moore, J. T., Pierce, B. C., & Schmitt, A. (2007).** Combinators for bidirectional tree transformations: A linguistic approach to the view-update problem. *ACM TOPLAS*, 29(3), Article 17.
- **Howard, W. A. (1980).** The formulae-as-types notion of construction. In *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press, 479–490.
- **Kamp, H. (1981).** A theory of truth and semantic representation. In *Formal Methods in the Study of Language*, Mathematical Centre Tracts 135, 277–322. (See also Kamp, H., & Reyle, U., *From Discourse to Logic*, Kluwer, 1993.)
- **Knuth, D. E. (1968).** Semantics of context-free languages. *Mathematical Systems Theory*, 2(2), 127–145.
- **Lambek, J. (1958).** The mathematics of sentence structure. *American Mathematical Monthly*, 65(3), 154–170. (See also Lambek, J., & Scott, P. J., *Introduction to Higher-Order Categorical Logic*, Cambridge University Press, 1986.)
- **Pnueli, A., Siegel, M., & Singerman, E. (1998).** Translation validation. *TACAS 1998*, LNCS 1384, 151–166.
- **Rissanen, J. (1978).** Modeling by shortest data description. *Automatica*, 14(5), 465–471.
