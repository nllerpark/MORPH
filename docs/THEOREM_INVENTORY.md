# MORPH Mathematical Theorem Inventory (19 Lean 4 Modules)

This inventory catalogs the machine-checked Lean 4 metatheory in `src/lean/` (built via `lake build Morphed` — **40/40 build jobs, 0 errors, 0 warnings, zero `sorry`, zero `admit`, zero `sorryAx`, zero custom axioms**; 338 machine-counted top-level declarations, 142 of them `theorem`/`lemma`) and explicitly separates **abstract Lean metatheoretical guarantees** from **executable Python implementation guarantees**.

## Epistemic Status Legend
- **`KERNEL-VERIFIED THEOREM`**: Proved inside Lean 4's kernel with only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms.
- **`ABSTRACT METATHEORETICAL GUARANTEE`**: Kernel-verified theorem over a formal Lean model of MORPH's calculus/IR (does **not** by itself mechanize the Python code).
- **`EXECUTABLE IMPLEMENTATION GUARANTEE`**: Runtime certificate emitted by Python and re-checked directly by Lean 4's kernel per compiled theorem (`MorphCertValidator.lean` `decide` + `independent_oracle.py` `P ↔ Q`).
- **`EXPERIMENTALLY VERIFIED BEHAVIOR`**: Validated via regression tests, adversarial mutations, or controlled benchmarks.
- **`OPEN OBLIGATION`**: Known unmechanized boundary or unsupported fragment.

---

## 1. Round 1–3 Core Metatheory & Certified Translation Validation (Modules 1–7)

| Module | Key Declarations | Axioms | Semantic Fragment | Implementation Correspondence | Status |
|--------|-----------------|--------|-------------------|-------------------------------|--------|
| `src/lean/Morphed.lean` | `Expr`/`Ty` inductives, `eval`, `eval_int` (integer evaluation of the core typed model) | none | Core typed proof state model | Formal model of MORPH type discipline | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/SemanticIntegrity.lean` | Semantic fingerprint & boundary lemmas | Standard Lean | Source-hash integrity | Mirrors `src/morph/passes/semantic_audit.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/RepresentationBoundary.lean` | Representation-boundary separation lemmas | Standard Lean | Boundary discipline | Mirrors `src/morph/security.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphRuntime.lean` | Standalone runtime helpers (`sq_nonneg`, etc.) | Standard Lean | `lean-core` Init/Std backend | Imported directly by generated `lean-core` proofs | `KERNEL-VERIFIED THEOREM` (`EXECUTABLE IMPLEMENTATION GUARANTEE`) |
| `src/lean/MorphMetatheory.lean` | `morphed_type_soundness` (Progress & Type Preservation), `validBlock_sound`, `scoped_case_split_sound`, `scope_weakening`, `independent_swap_sound`, `frontend_independence`, `statement_preservation` | Standard Lean | Scoped IR blocks & multi-frontend lowering model | Abstract model of `src/morph/ir.py` & `dependency.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphCertValidator.lean` | `validateStmtCert_sound : validateStmtCert src tgt cert = true → SemanticallyEquivalent src tgt` | `propext`, `Classical.choice`, `Quot.sound` | Scalar `Nat`/`Int`/`Rat` arithmetic + FOL + quantifiers + binder-capture freedom | **Directly executed per compiled theorem** via emitted `_cert_valid := by decide` and `_sem_equiv` | `KERNEL-VERIFIED THEOREM` (`EXECUTABLE IMPLEMENTATION GUARANTEE`) |
| `src/lean/MorphScheduling.lean` | `exists_admissible_schedule`, `adjacent_swap_preserves_admissible`, `connected_by_independent_swaps`, `valid_under_admissible_schedule`, `global_scheduling_invariance`, `scoped_block_scheduling_invariance` | `propext` / Standard Lean | Explicit + implicit + metavariable deps across `flat`/`caseSplit`/`induction` scopes | Formal justification for `src/morph/passes/dependency.py` & `context_pressure_scheduling.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |

---

## 2. Round 4 Mathematical Linguistics, Information Theory & Complexity (Modules 8–11, 27 Declarations)

| Module | Key Declarations | Axioms | Semantic Fragment | Implementation Correspondence | Status |
|--------|-----------------|--------|-------------------|-------------------------------|--------|
| `src/lean/MorphLambek.lean` | `compositionality_rdiv`, `compositionality_ldiv`, `left_residuation`, `right_residuation`, `grammatical_not_logically_valid`, `sem_id_comp`, `sem_comp_id`, `sem_comp_assoc`, `compile_preserves_id` | **None** | Noncommutative Lambek calculus (`\`, `/`, `⊗`) + Montague semantics (`Type 0`) | Formal basis for `src/morph/linguistics/lambek_grammar.py` & `compositional_semantics.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphDiscourse.lean` | `introEntity_preserves_wf`, `introAssumption_preserves_wf`, `deriveEstablished_preserves_wf`, `discharged_hyp_inaccessible`, `attr_div_sound`, `transduceExpr_preserves_denotation`, `transduceProp_preserves_denotation` | None / Standard Lean | DRS `D=(U,C,H,B,E,O)`, partial division `b ≠ 0`, nameless De Bruijn transducers | Formal basis for `discourse_context.py`, `attribute_constraints.py`, `tree_transducer.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphInformation.lean` | `det_preservation_implies_zero_risk_loss`, `sufficiency_not_logical_validity`, `fin_pigeonhole`, `zero_distortion_cardinality_bound`, `mdl_amortized_dominance`, `mdl_overhead_counterexample` | Standard Lean | Finite distributions, lossless encoding, cardinality lower bounds, MDL | Formal basis for `src/morph/information/metrics.py` & `COMPACT_MORPH_SPEC` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphRepComplexity.lean` | `certified_representation_transfer` (Thm A), `admin_transfer_and_separation` (Thms B & D), `complexity_transfer_lower_bound` (Thm E), `context_pressure_scheduling_reduction`, `dag_sharing_sound` | None / Standard Lean | Vector `(mathCost, adminCost)`, `peakLiveContext`, scoped list dedup | Formal basis for `metrics.py`, `semantic_compression.py`, `context_pressure_scheduling.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |

---

## 3. Round 5 Bidirectional Semantics, Proof Decompilation & Exposition (Modules 12–16, 23 Declarations)

| Module | Key Declarations | Axioms | Semantic Fragment | Implementation Correspondence | Status |
|--------|-----------------|--------|-------------------|-------------------------------|--------|
| `src/lean/MorphReverseSemantics.lean` | `decodeLeanExpr_sound`, `reverse_statement_soundness` (**Thm A**), `decode_encode_expr`, `forward_reverse_semantic_stability` (**Thm D**), `unsupported_never_approximated` | None / Standard Lean | Partial decoder `D_Lean : LeanPropAST ⇀ SourceProp` over scalar arithmetic + FOL; explicit `lopaque`/`lnatSub` rejection | Formal model of `src/morph/reverse/expression_decoder.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphProofDecompilation.lean` | `proof_decompilation_soundness` (**Thm B**), `recompileND_sound`, `compositional_decompilation` (**Thm H**), `decompile_scope_preservation` (**Thm G**) | None / `propext` | Curry–Howard proof terms (`lam`, `app`, `And`, `Or`, `exfalso`, `emCase`, `thmRef`) ↔ scoped `NDDeriv` | Formal model of `src/morph/reverse/proof_term_decoder.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphSemanticGeneration.lean` | `interp_genPhrase`, `parse_genDiscourseProof`, `semantic_generation_soundness` (**Thm C**), `discourse_non_uniqueness` | None / `propext` | Controlled mathematical discourse AST with independent `parseDiscourseToND` | Formal model of `src/morph/linguistics/semantic_generation.py` & `discourse_generation.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphExpositionCompression.lean` | `elimUnusedSteps_length_le`, `elimUnused_sound` (**Thm F1**), `eqChain_compression_sound` (**Thm F2**), `shortest_not_clearest_tradeoff` | None / `propext` | Unused-step elimination, transitive equality-chain fusion, vector `HumanExpCost` | Formal model of `src/morph/exposition/proof_compression.py` & `exposition_metrics.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |
| `src/lean/MorphBidirectional.lean` | `reverse_forward_verification` (**Thm E**), `roundTripProp_semEquiv`, `quotient_roundtrip_id`, `forward_non_injective_info_loss`, `prism_det_exposition_sufficiency`, `statistical_sufficiency_not_proof_validity` | None / Standard Lean | End-to-end `Lean → ND → Discourse → Parse → Lean`, semantic quotient retraction, elaboration non-injectivity, PRISM sufficiency | Formal basis for `reverse_pipeline.py` & `exposition_metrics.py` | `KERNEL-VERIFIED THEOREM` (`ABSTRACT METATHEORETICAL GUARANTEE`) |

---

## 3b. Round 6 Justification-Preserving Round-Trip (Module 17, 3 Declarations)

| Module | Key Declarations | Axioms | Semantic Fragment | Implementation Correspondence | Status |
|--------|-----------------|--------|-------------------|-------------------------------|--------|
| `src/lean/MorphJustification.lean` | `sos_chain_inference_preserving` (**J1**), `chain_premises_kernel_discharged` (**J2**), `loose_fragment_not_inferential` (**J3**) | `[propext, Classical.choice, Quot.sound]` | The emitted SOS AM-GM discourse-chain fragment over any ordered field (premise-driven `sub_nonneg` rearrangement; premises discharged by `MorphRuntime`); Int counterexample (x=5, y=z=1) proving the structural fragment gate necessary | Formal basis for `discourse_generation.py` explicit chains, `certificate_decoder.py` structural AM-GM gate, and `proof_term_decoder.py` wrapper suppression | `KERNEL-VERIFIED THEOREM` (`CONCRETE FRAGMENT GUARANTEE`) |

---

## 3c. Round 8 Arithmetic Certificate Reconstruction (Module 18, 7 Declarations)

| Module | Key Declarations | Axioms | Semantic Fragment | Implementation Correspondence | Status |
|--------|-----------------|--------|-------------------|-------------------------------|--------|
| `src/lean/MorphArithmetic.lean` | `normal_form_chain_sound` (**J4**, axiom-free), `difference_certificate_{lt,le,gt,ge,eq,ne}` (**J5**) | J4: none; J5: `[propext, Quot.sound]` | Ring normal-form chains over genuine commutative-ring binders; hypothesis-free integer difference certificates with the full orientation table | Formal basis for `src/morph/reverse/normal_form.py` and the M1 discourse-chain emitters; reconstructed steps are labeled `CERTIFIED_ALTERNATIVE_DERIVATION` (never an exact recovery of `ring`/`omega` internals) | `KERNEL-VERIFIED THEOREM` (`CONCRETE FRAGMENT GUARANTEE`) |

## 3d. Round 8 Certified Exact 2×2 Matrix Fragment (Module 19)

| Module | Key Declarations | Axioms | Semantic Fragment | Implementation Correspondence | Status |
|--------|-----------------|--------|-------------------|-------------------------------|--------|
| `src/lean/MorphMatrixCert.lean` | `Mx4` model, `denoteMat`/`denoteScal`/`denoteMatProp`, `MatEnvAgrees`, `MatSemanticallyEquivalent`, `noBinderCapture`, `validateMatStmtCert`, `validateMatStmtCert_sound`, bridges `mat2OfMx4_*`, `mat2_ext`, `evalMat2_eq_denoteMat` (axiom-free), `evalScal2_eq_denoteScal` | none / `[propext]` per declaration | Exact 2×2 matrices over `Int`/`Nat`/`Rat` with `det`/`trace`/`transpose`/scalar arithmetic; independent compositional semantics; non-circular bi-implicational equivalence | Formal basis for `build_matrix_translation_certificate` (`src/morph/passes/cert_builder.py`) and the emitted `_mat_cert_valid := by decide` + `_mat_sem_equiv` obligations; second independent certified stack beside the scalar fragment | `KERNEL-VERIFIED THEOREM` (`EXECUTABLE IMPLEMENTATION GUARANTEE`) |

---

## 4. Explicit Remaining Trusted Computing Base (TCB)
1. **Lean 4 Kernel & Standard Library**: Trusted foundation for all proof checking and `#print axioms`.
2. **Surface Character Lexing / Parsing (`OPEN OBLIGATION`, OB-R4-01)**: Python's `ast.parse`, TeX tokenizer, and discourse sentence segmentation are implemented in Python (bounded by `FrontendTransducerCertificate` De Bruijn hashing and `independent_oracle.py`). Round 8 M5a extends the same certified boundary to the TeX proof-environment frontend (theorem environment + `\begin{proof}` documents, line-preserving discourse lowering, `docs/ROUND8_TEX_PROOF_FRONTEND.md`); the surface-lexing TCB itself is unchanged and remains open.
3. **Non-Scalar Mathlib Fragment (`OPEN OBLIGATION`)**: Theorems involving Hilbert spaces, matrices, measures, and filters outside `MorphCertValidator.lean`'s scalar fragment rely on `independent_oracle.py`'s kernel-checked `P_oracle ↔ Q_emitted` theorem and `#check` elaborated-type auditing.
4. **Python Reverse-Compiler Orchestration**: `MorphReverseSemantics.lean` and `MorphProofDecompilation.lean` prove soundness of the formal algorithms; executable fidelity of the Python reverse pipeline is additionally checked per-theorem via De Bruijn re-parsing (`EXPOSITION_SEMANTICALLY_CERTIFIED`) and optional Lean-kernel round-trip compilation (`ROUND_TRIP_VERIFIED`).
5. **Tactic-Family Detection Heuristics (`OPEN OBLIGATION`, Round 6)**: certificate-family detection (kernel `proof_deps` evidence), the wrapper-plumbing head set (`le_of_not_gt`, `of_eq_true`, `id`, `congrArg`), and the structural AM-GM fragment gate are Python heuristics; every reconstructed step is labeled with its `ReconstructionKind`, and emitted chains are kernel-adjudicated on round-trip (J1–J3 mechanize the AM-GM fragment they govern).
6. **Live-Resolution Import Candidates (Round 6 — OB-R6-03, `DISCHARGED` Round 8 M4)**: `lean-mathlib` exact-name resolution now consults a persistent version-keyed index over the live environment (504,733 theorems; 37,769 unsafe names skipped and counted, never indexed) and elaborates hits under their indexed declaring module; names outside the legacy candidate domains resolve (end-to-end Cauchy–Schwarz `PROVED`), invented names never resolve at any entry point, and `MORPH_NO_ENV_INDEX=1` restores the Round-6 legacy behavior; `docs/ROUND8_MATHLIB_SEMANTIC_LINKER.md`.
