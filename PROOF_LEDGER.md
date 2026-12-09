# Proof Ledger

The **Proof Ledger** records the verification status and Lean kernel axiom audit
of formal theorems in the MORPH repository.

## Core Lean Library Theorems (`lake build Morphed`)

| Theorem | Location | Status | Kernel Axioms |
|---|---|---|---|
| `Morphed.eval_int` | `src/lean/Morphed.lean` | PROVED | none |
| `tr_preserves_type` | `src/lean/SemanticIntegrity.lean` | PROVED | none |
| `tr_preserves_eval` | `src/lean/SemanticIntegrity.lean` | PROVED | none |
| `preserves_comp` | `src/lean/RepresentationBoundary.lean` | PROVED | `[propext]` |
| `representation_boundary_integrity` | `src/lean/RepresentationBoundary.lean` | PROVED | `[propext]` |
| `Morph.mul_nonneg_of_nonneg` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.mul_self_nonneg` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.sq_nonneg` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.am_gm_two` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.four_mul_le_add_sq` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.div_pos_of_pos` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.ordered_field_nonvacuous` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.gauss_sum_nat` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Mat2.det_mul` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Mat2.trace_add` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Mat2.trace_mul_comm` | `src/lean/MorphRuntime.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Metatheory.morphed_type_soundness` | `src/lean/MorphMetatheory.lean` | PROVED | `[propext, Quot.sound]` |
| `Morph.Metatheory.validBlock_sound` | `src/lean/MorphMetatheory.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Metatheory.scoped_case_split_sound` | `src/lean/MorphMetatheory.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Metatheory.scope_weakening` | `src/lean/MorphMetatheory.lean` | PROVED | none |
| `Morph.Metatheory.independent_swap_sound` | `src/lean/MorphMetatheory.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Metatheory.frontend_independence` | `src/lean/MorphMetatheory.lean` | PROVED | none |
| `Morph.Metatheory.statement_preservation` | `src/lean/MorphMetatheory.lean` | PROVED | none |
| `Morph.Cert.validateTyCert_sound` | `src/lean/MorphCertValidator.lean` | PROVED | none |
| `Morph.Cert.envAgrees_cons` | `src/lean/MorphCertValidator.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Cert.validateExprCert_sound` | `src/lean/MorphCertValidator.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Cert.validatePropCert_sound` | `src/lean/MorphCertValidator.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Cert.validateStmtCert_sound` | `src/lean/MorphCertValidator.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Scheduling.exists_admissible_schedule` | `src/lean/MorphScheduling.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Scheduling.adjacent_swap_preserves_admissible` | `src/lean/MorphScheduling.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Scheduling.connected_by_independent_swaps` | `src/lean/MorphScheduling.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Scheduling.valid_under_admissible_schedule` | `src/lean/MorphScheduling.lean` | PROVED | `[propext]` |
| `Morph.Scheduling.global_scheduling_invariance` | `src/lean/MorphScheduling.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Scheduling.scoped_block_scheduling_invariance` | `src/lean/MorphScheduling.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |

## Compiled End-to-End Benchmarks (`benchmarks/generated/`)

| ID | Category | Theorem | Generated Lean | Statement Preserved | Status | Kernel Axioms |
|---|---|---|---|---|---|---|
| A | Polynomial identities | `(a - b)^2 = a^2 - 2ab + b^2` | `Bench_A.lean` | Yes (Python + TeX + Discourse) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| B | Elementary real inequalities | `2ab <= a^2 + b^2` | `Bench_B.lean` | Yes (Python + TeX + Discourse) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| C | Rational arithmetic | `b != 0 -> (a / b) * b = a` | `Bench_C.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| D | Integer arithmetic | `2n + 1 != 2n` | `Bench_D.lean` | Yes (Python + TeX) | PROVED | `[propext, Quot.sound]` |
| E | Quantified propositions | `forall x : Int, exists y : Int, x + y = 0` | `Bench_E.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| F | Implications & conjunctions | `(P /\ Q) -> (Q /\ P)` | `Bench_F.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| G | Scoped case analysis | `0 <= x^2` via `by_cases (0 <= x)` | `Bench_G.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| H | Explicit theorem composition | `4ab <= (a + b)^2` via `am_gm_two`, `add_sq_expand` | `Bench_H.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| I | Finite sums | `2 * sum_{i=0}^n i = n(n + 1)` | `Bench_I.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| J | Basic induction | `2 * sum_{i=0}^n i = n(n + 1)` by induction | `Bench_J.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| K | Matrix identities | `det(A * B) = det(A) * det(B)` (`Mat2 Int`) | `Bench_K.lean` | Yes (Python + TeX) | PROVED | `[propext, Classical.choice, Quot.sound]` |
| L | Exact computational certificates | `17^2 + 144^2 = 145^2` via `decide` | `Bench_L.lean` | Yes (Python + TeX) | PROVED | none |

## Round 2 Mathlib Benchmarks (`benchmarks/mathlib_generated/`, `lean-mathlib` / Mathlib `06535612`, `v4.35.0-rc2`)

| ID | Category | Theorem | Generated Lean | Highest Trust Stage | Kernel Axioms |
|---|---|---|---|---|---|
| A | Linear algebra & linear maps | `T (a • x + b • y) = a • T x + b • T y` | `Mathlib_A.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| B | Matrix multiplication & determinants | `(A * B).det = A.det * B.det` (`Matrix (Fin n) (Fin n) ℤ`) | `Mathlib_B.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| C | Inner product spaces | `inner ℝ (x + y) z = inner ℝ x z + inner ℝ y z` | `Mathlib_C.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| D | Cauchy-Schwarz inequalities | `\|inner ℝ x y\| ≤ ‖x‖ * ‖y‖` | `Mathlib_D.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| E | Orthogonal projections | `inner ℝ (K.starProjection x) y = inner ℝ x (K.starProjection y)` | `Mathlib_E.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| F | Operator norm inequalities | `‖S.comp T‖ ≤ ‖S‖ * ‖T‖` | `Mathlib_F.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| G | Finite-dimensional spectral arguments | Symmetric `T`, `T u = λ • u`, `T v = μ • v`, `λ ≠ μ` → `inner ℝ u v = 0` | `Mathlib_G.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| H | Group homomorphisms | `f (x * y⁻¹) = f x * (f y)⁻¹` | `Mathlib_H.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| I | Ring and field identities | `(a + b)^3 = a^3 + 3a^2b + 3ab^2 + b^3` in arbitrary `[CommRing R]` | `Mathlib_I.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| J | Modular arithmetic & congruences | `a ≡ b [ZMOD n] → c ≡ d [ZMOD n] → a * c ≡ b * d [ZMOD n]` | `Mathlib_J.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| K | Limits and continuity | `Tendsto f atTop (nhds L1) → Tendsto g atTop (nhds L2) → Tendsto (f+g) atTop (nhds (L1+L2))` | `Mathlib_K.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| L | Finite sums & quantitative bounds | `(∀ i < n, f i ≤ c) → ∑ i ∈ range n, f i ≤ n * c` | `Mathlib_L.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| M | Measure-theoretic statements | `A ⊆ B → μ A ≤ μ B` | `Mathlib_M.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| N | Complex arithmetic | `starRingEnd ℂ (z + w) = starRingEnd ℂ z + starRingEnd ℂ w` | `Mathlib_N.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| O | Structured induction | `∀ n : ℕ, n < 2 ^ n` by induction | `Mathlib_O.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| H1 | Held-out: Matrix trace cyclic | `trace (A * B) = trace (B * A)` | `Mathlib_H1.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| H2 | Held-out: Operator pointwise bound | `‖T x‖ ≤ ‖T‖ * ‖x‖` | `Mathlib_H2.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| H3 | Held-out: Continuity of sum | `Continuous f → Continuous g → Continuous (fun x => f x + g x)` | `Mathlib_H3.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| H4 | Held-out: Measure subadditivity | `μ (A ∪ B) ≤ μ A + μ B` | `Mathlib_H4.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |
| H5 | Held-out: Complex difference of squares | `(z + w) * (z - w) = z^2 - w^2` | `Mathlib_H5.lean` | `SEMANTICALLY_CERTIFIED` | `[propext, Classical.choice, Quot.sound]` |

## Round 3 Research-Level Mathlib Benchmarks (`benchmarks/research_generated/`, `lean-mathlib`)

| ID | Area | Theorem | Generated Lean | `P ↔ Q` Cert | Highest Trust Stage |
|---|---|---|---|---|---|
| R1 | Finite-dimensional Hilbert spaces | `‖x + y‖^2 + ‖x - y‖^2 = 2‖x‖^2 + 2‖y‖^2` | `Research_R1.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R2 | Orthogonal decompositions | `x = P_K(x) + (x - P_K(x))` | `Research_R2.lean` | N/A (Subspace instance) | `SEMANTICALLY_CERTIFIED` |
| R3 | Operator inequalities | `‖S + T‖ ≤ ‖S‖ + ‖T‖` | `Research_R3.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R4 | Positive semidefinite matrices | `Matrix.PosSemidef (Aᴴ * A)` over `ℝ` | `Research_R4.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R5 | Schur complements | `0 < a ∧ 0 ≤ ac - b^2 → 0 ≤ ax^2 + 2bxy + cy^2` | `Research_R5.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R6 | Determinant identities | `det(Aᵀ * B) = det(A) * det(B)` | `Research_R6.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R7 | Norm estimates | `\|‖x‖ - ‖y‖\| ≤ ‖x - y‖` | `Research_R7.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R8 | Exact rational certificates | `(1/2)^2 + (1/3)^2 < 1/2` (`norm_num`) | `Research_R8.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R9 | Convergence arguments | `Tendsto f L1 → Tendsto g L2 → Tendsto (c·f + g) (c·L1 + L2)` | `Research_R9.lean` | Yes | `SEMANTICALLY_CERTIFIED` |
| R10 | Valuation & congruence arithmetic | `a ≡ b [ZMOD n] → a^k ≡ b^k [ZMOD n]` | `Research_R10.lean` | Yes | `SEMANTICALLY_CERTIFIED` |

All entries above contain zero `sorry`, zero `admit`, and zero custom axioms.


---

## Round 4 Machine-Checked Lean 4 Metatheory Declarations (27 Declarations across 4 New Modules)

| Module | Declarations | Status | Axioms |
|--------|-------------|--------|--------|
| `src/lean/MorphLambek.lean` (`Morph.Linguistics`) | `compositionality_rdiv`, `compositionality_ldiv`, `left_residuation`, `right_residuation`, `grammatical_not_logically_valid`, `sem_id_comp`, `sem_comp_id`, `sem_comp_assoc`, `compile_preserves_id` | PROVED | None |
| `src/lean/MorphDiscourse.lean` (`Morph.Discourse`) | `introEntity_preserves_wf`, `introAssumption_preserves_wf`, `deriveEstablished_preserves_wf`, `discharged_hyp_inaccessible`, `attr_div_sound`, `transduceExpr_preserves_denotation`, `transduceProp_preserves_denotation` | PROVED | None / Standard Lean (`propext`, `Classical.choice`, `Quot.sound`) |
| `src/lean/MorphInformation.lean` (`Morph.Information`) | `det_preservation_implies_zero_risk_loss`, `sufficiency_not_logical_validity`, `fin_pigeonhole`, `zero_distortion_cardinality_bound`, `mdl_amortized_dominance`, `mdl_overhead_counterexample` | PROVED | Standard Lean (`propext`, `Classical.choice`, `Quot.sound`) |
| `src/lean/MorphRepComplexity.lean` (`Morph.Complexity`) | `certified_representation_transfer`, `admin_transfer_and_separation`, `complexity_transfer_lower_bound`, `context_pressure_scheduling_reduction`, `dag_sharing_sound` | PROVED | None / Standard Lean (`propext`, `Classical.choice`, `Quot.sound`) |

All 11 Lean modules (`lake build Morphed`, 24 jobs) contain zero `sorry`, zero `admit`, zero `sorryAx`, and zero custom axioms.


---

## Round 5 Machine-Checked Lean 4 Bidirectional Metatheory Declarations (23 Declarations across 5 New Modules)

| Module | Declarations | Status | Axioms |
|--------|-------------|--------|--------|
| `src/lean/MorphReverseSemantics.lean` (`Morph.Reverse`) | `decodeLeanExpr_sound`, `reverse_statement_soundness`, `decode_encode_expr`, `forward_reverse_semantic_stability`, `unsupported_never_approximated` | PROVED | None / Standard Lean |
| `src/lean/MorphProofDecompilation.lean` (`Morph.Decomp`) | `proof_decompilation_soundness`, `recompileND_sound`, `compositional_decompilation`, `decompile_scope_preservation` | PROVED | None / `propext` |
| `src/lean/MorphSemanticGeneration.lean` (`Morph.SemGen`) | `interp_genPhrase`, `parse_genDiscourseProof`, `semantic_generation_soundness`, `discourse_non_uniqueness` | PROVED | None / `propext` |
| `src/lean/MorphExpositionCompression.lean` (`Morph.ExpComp`) | `elimUnusedSteps_length_le`, `elimUnused_sound`, `eqChain_compression_sound`, `shortest_not_clearest_tradeoff` | PROVED | None / `propext` |
| `src/lean/MorphBidirectional.lean` (`Morph.Bidirectional`) | `reverse_forward_verification`, `roundTripProp_semEquiv`, `quotient_roundtrip_id`, `forward_non_injective_info_loss`, `prism_det_exposition_sufficiency`, `statistical_sufficiency_not_proof_validity` | PROVED | None / Standard Lean |

All 16 Lean modules (`lake build Morphed`, 34 jobs) contain zero `sorry`, zero `admit`, zero `sorryAx`, and zero custom axioms.


---

## Round 6 Machine-Checked Lean 4 Justification Declarations (3 Declarations, 1 New Module)

| Theorem | Location | Status | Kernel Axioms |
|---|---|---|---|
| `Morph.Just.sos_chain_inference_preserving` (J1) | `src/lean/MorphJustification.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Just.chain_premises_kernel_discharged` (J2) | `src/lean/MorphJustification.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Just.loose_fragment_not_inferential` (J3) | `src/lean/MorphJustification.lean` | PROVED | `[propext, Classical.choice, Quot.sound]` |

All 17 Lean modules (`lake build Morphed`, 36 jobs) contain zero `sorry`, zero
`admit`, zero `sorryAx`, and zero custom axioms.

## Round 6 True Round-Trip Verification (actual Lean 4 kernel, 2026-12-07)

| Target | Profile | Highest Status | Round-Trip | Explicit Justification |
|---|---|---|---|---|
| `elem_01_sq_sum` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | note (OB-R6-01) |
| `elem_07_am_gm_2` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | yes (`By theorem sq_nonneg` chain) |
| `elem_11_rat_div_cancel` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | yes (`Since hb, h_field`) |
| `elem_14_int_succ_lt` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | note (OB-R6-01) |
| `elem_17_int_trans` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | yes (`Since h1, h2`) |
| `elem_27_pythag_345` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | yes (`Certify`) |
| `struct_01_lemma_a` | lean-core | ROUND_TRIP_VERIFIED | PROVED | yes |
| `struct_03_chain_3` | lean-core | ROUND_TRIP_VERIFIED | PROVED | yes |
| `struct_08_eq_chain` | lean-core | ROUND_TRIP_VERIFIED | PROVED | yes |
| `struct_18_comp_cert_large` | lean-core | ROUND_TRIP_VERIFIED | PROVED | yes |

Raw results: `benchmarks/round6_roundtrip_results.json`. Test suite: 89/89 OK
(80 baseline + 9 Round 6). Note: `elem_01`/`elem_14` pass as kernel-checked
alternative derivations with `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` recorded
(obligation OB-R6-01) — statement re-establishment and derivation fidelity are
reported independently.

## Round 8 Arithmetic Certificate Metatheory & Round-Trip Re-Verification (actual Lean 4 kernel, 2026-12-08)

`lake build Morphed`: **18 modules, 38 jobs**, 0 errors/warnings. New module
`src/lean/MorphArithmetic.lean` (M1, OB-R6-01 discharge):

| Theorem | Location | Status | Kernel Axioms |
|---|---|---|---|
| `Morph.Arithmetic.normal_form_chain_sound` (J4) | `src/lean/MorphArithmetic.lean` | PROVED | none |
| `Morph.Arithmetic.difference_certificate_lt` (J5) | `src/lean/MorphArithmetic.lean` | PROVED | `[propext, Quot.sound]` |
| `Morph.Arithmetic.difference_certificate_le` (J5) | `src/lean/MorphArithmetic.lean` | PROVED | `[propext, Quot.sound]` |
| `Morph.Arithmetic.difference_certificate_gt` (J5) | `src/lean/MorphArithmetic.lean` | PROVED | `[propext, Quot.sound]` |
| `Morph.Arithmetic.difference_certificate_ge` (J5) | `src/lean/MorphArithmetic.lean` | PROVED | `[propext, Quot.sound]` |
| `Morph.Arithmetic.difference_certificate_eq` (J5) | `src/lean/MorphArithmetic.lean` | PROVED | `[propext, Quot.sound]` |
| `Morph.Arithmetic.difference_certificate_ne` (J5) | `src/lean/MorphArithmetic.lean` | PROVED | `[propext, Quot.sound]` |

All 18 Lean modules contain zero `sorry`, zero `admit`, zero `sorryAx`, and zero
custom axioms.

Round 8 re-verification of the 10 Round 5 true-round-trip targets
(`benchmarks/round8_roundtrip_results.json`; Round 6 raw results preserved
unmodified): **10/10 `ROUND_TRIP_VERIFIED`**. M1 discharge moves the two
OB-R6-01 targets from noted alternative derivations to fully justified chains:

| Target | Profile | Highest Status | Round-Trip | Explicit Justification |
|---|---|---|---|---|
| `elem_01_sq_sum` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | yes (`Have h_nf_lhs`/`Have h_nf_rhs`/`Since …, h_final` normal-form chain; OB-R6-01 discharged) |
| `elem_14_int_succ_lt` | lean-mathlib | ROUND_TRIP_VERIFIED | PROVED | yes (`Have h_diff`/`Since h_diff, h_final` difference certificate; OB-R6-01 discharged) |

The other 8 targets are unchanged from Round 6 (all `ROUND_TRIP_VERIFIED`;
`elem_07`/`elem_11` SOS/field chains, `elem_17`/`struct_*` dependency-declared
paths). Reconstructed chain steps are labeled `CERTIFIED_ALTERNATIVE_DERIVATION`
— they are independently kernel-verified alternative derivations, not recoveries
of `ring`/`omega` execution histories. Test suite: **112/112 OK** (89 established
+ 23 Round 8); Round 6 `test_05` updated to assert the now-justified difference
chain. Report: `docs/ROUND8_CERTIFICATE_RECONSTRUCTION.md`.

## Round 8 M2 Structured Case Analysis & Induction — Kernel Round-Trip Verification (actual Lean 4 kernel, 2026-12-08)

`lake build Morphed`: unchanged — **18 modules, 38 jobs**, 0 errors/warnings.
M2 adds **no new metatheorems**: structural-induction soundness is the kernel's
`Nat.rec` itself (a MORPH-side restatement would add no guarantee the kernel does
not enforce); case-split composition remains backed by the existing
`Morph.Metatheory.scoped_case_split_sound` and `scope_weakening`.

New executable mechanisms (Python, deterministic, LLM-free):

| Mechanism | Location | Role |
|---|---|---|
| Capture-avoiding named substitution | `src/morph/semantics/substitution.py` | `Nat.rec` motive instances `motive 0` / `motive k` / `motive (k+1)`; quantifier/lambda capture avoidance; `SubstitutionUnsupported` refusal for untraversable binder types |
| Genuine induction decoding | `src/morph/reverse/proof_term_decoder.py` (`_decode_induction_certificate`) | recursor shape identification, induction-variable resolution, motive-is-goal gate; unrecognizable shapes disclose honestly (fabricated placeholder branches removed) |
| Case-split condition carrier | `DerivStep.case_condition` | machine-checked condition `PropExpr`, never prose-scraped |
| Induction certificate carrier | `DerivStep.induction_data` (`InductionCertificate`) | faithful motive instances + fresh names + motive-is-goal flag, propagated through compression |
| Discourse integrity gates | `src/morph/linguistics/discourse_generation.py` | motive-is-goal gate + motive-instance consistency gate before any `By induction on` emission |

Kernel round trips (`lean-core` profile; raw sweep in the Round 8 M2 test
`TestStructuredRoundtrip`):

| Target | Structure | Highest Status | Round-Trip | Explicit Justification |
|---|---|---|---|---|
| `struct_04_case_sign` | classical case split | ROUND_TRIP_VERIFIED | PROVED | yes (`Consider two cases` / `Case 1 (h_pos)` / `Case 2 (h_neg)`; OB-R6-02 discharged) |
| `struct_06_ind_add_zero` | `Nat.rec` induction | ROUND_TRIP_VERIFIED | PROVED | yes (`By induction on n` / `Base case` / `Inductive step (k, ih)`; OB-R6-02 discharged) |
| `struct_07_ind_zero_add` | `Nat.rec` induction | ROUND_TRIP_VERIFIED | PROVED | yes (same structure; motive `0 + x = x`) |
| `struct_05_nested_cases` | conjunction of cross-theorem subproofs | (kernel-proved) | PROVED | no — honest disclosure note + `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` (M4 territory) |

The 10 Round 5 true-round-trip targets were re-verified unchanged after M2
(10/10 `ROUND_TRIP_VERIFIED`; `benchmarks/round8_roundtrip_results.json`
preserved from M1 — re-run differs only in `elapsed_s` timings). Test suite:
**136/136 OK** (112 established + 24 Round 8 M2). Report:
`docs/ROUND8_STRUCTURED_DISCOURSE.md`.

## Round 8 M3 Certified Exact 2×2 Matrix Fragment — Kernel Verification (actual Lean 4 kernel, 2026-12-09)

`lake build Morphed`: **19 modules, 40 jobs**, 0 errors/warnings (new
`src/lean/MorphMatrixCert.lean`). M3 adds **no new scalar metatheorems**; it
adds a second, independent certified-translation stack for exact 2×2 matrices:

| Mechanism | Location | Role |
|---|---|---|
| Independent matrix model | `MorphMatrixCert.lean` (`Mx4`, `denoteMat/denoteScal/denoteMatProp`) | Compositional semantics independent of `Morph.Mat2` and of validation |
| Non-circular equivalence | `MatSemanticallyEquivalent` | Direct semantic bi-implication `∀ ρ, denote ρ src ↔ denote ρ tgt` |
| Two-environment soundness | `MatEnvAgrees` + `matEnvAgrees_cons` + `validate*_sound` | Kernel-checked rename-chain soundness (single-env would be unsound) |
| Capture guard | `noBinderCapture` | Kernel rejects captured binder correspondences |
| Faithful bridge | `mat2OfMx4`/`mx4OfMat2` + `evalMat2_eq_denoteMat` (axiom-free) | Model evaluation = runtime `Morph.Mat2` evaluation |
| Certificate builder | `src/morph/passes/cert_builder.py` (`build_matrix_translation_certificate`) | Parallel source/IR walk; explicit unsupported reasons |
| Obligation emission | `src/morph/backend/lean_emitter.py` | `_mat_cert_valid := by decide` + `_mat_sem_equiv` in the same compiled file |
| Reverse decoding | `src/morph/reverse/expression_decoder.py` | `Morph.Mat2` types + `det/trace/transpose/mk` heads |

Kernel-verified matrix identities (all `PROVED` with kernel-enforced matrix
certificates; `lean-core` profile): distributivity
`(A+B)*C = A*C + B*C`; det-multiplicativity `det(A*B) = det A * det B`;
trace-additivity `trace(A+B) = trace A + trace B`; transpose involution
`transpose(transpose A) = A`; `det(transpose A) = det A`; assumption-folded
`A*B = B*A → det(A*B) = det(B*A)`; `Mat2[Nat]` trace commutativity.

Kernel adversarial controls: corrupted certificate rejected (`decide`);
mutated statement rejected; binder capture (`∀X∀X. X = X` vs `∀A∀B. A = B`)
rejected by `noBinderCapture`; pure renaming validated positively.

Axiom profile: certificate obligations depend only on
`[propext, Classical.choice, Quot.sound]` — isolated-source investigation shows
the profile originates in Lean core `String` `BEq`/`List.lookup` reduction and
matches the scalar `validateStmtCert` obligations exactly. `evalMat2_eq_denoteMat`
is axiom-free; `evalScal2_eq_denoteScal`/`mat2_ext` use `[propext]`. Zero
`sorry`, zero custom axioms.

Test suite: **158/158 OK** (136 established + 22 Round 8 M3). Report:
`docs/ROUND8_NONSCALAR_CERTIFICATION.md`. **OB-R4-02 advanced (matrices
instance); Hilbert spaces, filters, measures remain open.**


## Round 8 M4 Environment-Backed Mathlib Semantic Linker — OB-R6-03 Discharge (2026-12-09)

M4 adds **no new metatheorems and no new Lean modules**; it is an
infrastructure discharge of OB-R6-03 with kernel-backed end-to-end evidence.

| Mechanism | Location | Role |
|---|---|---|
| Persistent theorem index | `src/morph/passes/env_index.py` | Live-environment `.thmInfo` fold → version-keyed TSV/gzip cache; honest unsafe-name skip counting |
| Version-keyed invalidation | `TheoremIndex.key_for`/`dir_for` | Toolchain/commit/schema changes force fresh state; pure functions, no silent stale reuse |
| Exact-module verification | `linker.py` `_verify_indexed`/`_elab_find` | Index hit elaborated under its indexed declaring module; tri-state (found / authoritative not-found / check-failed, no negative caching of failures) |
| Whole-environment search | `linker.py` `_search_via_index` | ≤48-name bounded batched enrichment; Round-2 scoring; empty hits not cached negative |
| Retrieval-source honesty | `theorem_registry.py` | `static` / `env_index` / `live_lean` / `concept_linker` recorded per entry; `describe_theorem` reports retrieval vs construction explicitly + kernel axioms |
| Fallback integrity | `get_index()` → `None` on core/no-mathlib/`MORPH_NO_ENV_INDEX=1`/build failure | Legacy path unchanged; the index only ever widens resolution |

Index facts (pinned `leanprover/lean4:v4.35.0-rc2` + Mathlib `06535612`):
783,048 constants scanned; **504,733 theorems indexed**; **37,769 unsafe names
skipped and counted** (542,502 = exact live `.thmInfo` total, verified at
build); 10,764 modules; build 82,990 ms once; load median 1,241 ms; lookup
~0.0001 ms; full-index search ~80–83 ms. Schema **v1→v2** after the v1
head-peeling defect (applied `.app` spines yielded `relation="?"`/empty
typeclasses; fixed with a spine-walking head extractor; v1 cache deleted —
stale content never reused).

Kernel-verified closure evidence: Cauchy–Schwarz via
`by_theorem("abs_real_inner_le_norm", x, y, proves=…)` compiles `PROVED` —
all five trust stages `True`, axiom audit clean
(`propext, Classical.choice, Quot.sound`), emitted import
`Mathlib.Analysis.InnerProductSpace.Basic` chosen by the linker, goal closed
by `exact abs_real_inner_le_norm x y`. With `MORPH_NO_ENV_INDEX=1` the same
source fails honestly (`UNKNOWN_THEOREM`) — the closed gap, demonstrated from
both sides. Fabricated names never resolve at lookup, verification, search,
or description entry points.

Test suite: **172/172 OK** (158 established + 14 Round 8 M4, 171.6 s).
Measured costs: `benchmarks/results/round08/env_index_report.json`
(`benchmarks/scripts/index_env_report.py`). Report:
`docs/ROUND8_MATHLIB_SEMANTIC_LINKER.md`. **OB-R6-03 discharged**; residual
limits (definitions/axioms not indexed, unsafe-name theorems legacy-only,
bounded enrichment, statement-level retrieval only) recorded in the report.

## Round 8 M5a TeX Proof-Environment Frontend — Scope-Preserving Discourse Lowering (2026-12-09)

M5a adds **no new metatheorems and no new Lean modules**; `lake build Morphed`
unchanged — **19 modules, 40 jobs**, 0 errors/warnings. M5a completes the TeX
frontend milestone started in the Round 7 plan (arms D/F activation remains
subject to the frozen benchmark protocol).

| Mechanism | Location | Role |
|---|---|---|
| Proof-environment locator | `src/morph/frontends/tex_frontend.py` | Theorem/lemma/proposition environment + bare `\begin{proof}`; two document shapes: (P1) theorem environment uniquely fixes name/binders/hypotheses/conclusion and the proof environment contributes steps only; (P2) proof-environment-only document whose body is a complete controlled discourse document; ambiguity/structure errors explicit (`AMBIGUOUS_TEX`, `STRUCTURE`, `UNSUPPORTED_TEX_ENV`) |
| Line-preserving proof-line conversion | `src/morph/frontends/tex_frontend.py` (`_tex_convert_fragment`, `tex_proof_to_discourse`) | Each supported TeX proof line converts to a controlled discourse line with line numbers preserved; IR spans remap through the conversion so diagnostics point at original TeX lines; unsupported proposition forms/macros rejected explicitly (`UNSUPPORTED_PROPOSITION_FORM`, `UNSUPPORTED_TEX_MACRO`, `UNRECOGNIZED_DISCOURSE`) |
| Statement-integrity gates | `src/morph/frontends/tex_frontend.py` | Theorem-environment vs proof-assumption conflict → `TEX_PROOF_STATEMENT_CONFLICT`; Goal line vs established theorem → `TEX_PROOF_GOAL_MISMATCH`; unreadable/empty proof body → `MISSING_CONCLUSION` (never a vacuous QED) |
| Brace tightening | `src/morph/frontends/tex_frontend.py` | Unclosed `{` / stray `}` in proof lines → explicit `UNBALANCED_BRACES` diagnostic with source column |
| Fragment-level certification | `src/morph/passes/tree_transducer.py` + `independent_oracle.py` | The frontend emits a `FrontendTransducerCertificate` (AST→IR De Bruijn hash; `transducer_preserves_statement`); surface-lexing TCB unchanged — OB-R4-01 remains open; no unrestricted TeX compilation claimed |

Kernel-verified end-to-end evidence (real Lean 4 kernel, `verify=True`):
AM-GM (P1 merged document), a P2 documentation proof, structural induction,
and classical case analysis all `PROVED` with clean `axiom_audit`
(`forbidden_axioms == []`); a two-file statement-only theorem environment +
P2 proof document compiles `PROVED` with `statement_check.preserved`; the
discourse-equivalence transducer certificate matches the AST→IR De Bruijn
hash (`frontend_cert.ir_debruijn_hash == cert.ast_debruijn_hash`).

Test suite: **54 M5a tests** (`tests/test_tex_proof_frontend.py`); full-suite
collection 240 → **243** after the translator fix below. Report:
`docs/ROUND8_TEX_PROOF_FRONTEND.md`.

## Round 8 Test-Infrastructure & Documentation Consolidation (2026-12-09)

* **Translator test-collection fix** (`8b5f597`): `src/morph_translator.py`
  `translate()` previously dropped assignment-only sources ("no expression
  found"); it now collects `lets` and uses the first assignment when no
  expression is present (the render-side `Expr.int 0` placeholder path already
  existed). `tests/test_translator.py` rewritten as a proper `unittest.TestCase`
  with tempfile isolation; the three original assertions preserved. The
  only in-repo consumer of `translate` (`semantic_integrity.py`, uses `1 + 2`)
  passes 2/2. Full-suite collection **243**.
* **Full-suite verification** (fresh, post-consolidation tree): **243/243 OK**
  (203.7 s); benchmark report consistency check **42/42** (exit 0);
  `lake build Morphed` **19 modules / 40 jobs**, 0 errors/warnings.
* **Documentation consolidation**: README §3 rewritten as a structured
  mathematical-foundations map (10 subsections) with a new §4 Original
  Mathematical Contributions (12 result families + formalized negative-results
  table); `docs/THEOREM_INVENTORY.md` extended to 19 modules / 40 jobs with
  Round 8 tables (`MorphArithmetic` J4/J5; `MorphMatrixCert`) and the
  `morphed_type_soundness` attribution corrected to `MorphMetatheory.lean`;
  `docs/MATHEMATICAL_FOUNDATIONS.md` gains Round 6, Round 8, and the
  integrated-framework sections; `PROGRESS.md` gains Round 7/8 entries;
  Round 7 manifest header metadata resolved without altering any experimental
  observation; `benchmarks/results/round08/CORRECTIONS.md` records the M4
  commit-amendment provenance (`b80e34c` → `b1321a8`); canonical phrasing
  "off-the-shelf local models without MORPH-specific fine-tuning" replaces
  "untrained local models" in live methodology/provenance documents (historical
  round records preserved verbatim).

## Round 8 Public Deterministic CI & Repo-Wide Axiom Audit (2026-12-09)
* **`lean-toolchain`** pinned to `leanprover/lean4:v4.36.0`; `lake build Morphed` green offline: 19 modules, 40 jobs, 0 errors/warnings.
* **`benchmarks/scripts/audit_axioms.py`** — per-declaration transitive axiom audit across all 19 metatheory modules: collects 142 top-level theorem/lemma declarations (namespace/section-stack aware, comment-stripped), prints `#print axioms` for each via `lake env lean`, and asserts dependencies ⊆ `{propext, Quot.sound, Classical.choice}`. **142/142 PASS**; profiles: 59× full classical, 38× none, 26× `propext`, 19× `Quot.sound+propext`. `sorryAx`/`sorry`/`admit`/custom axioms/`unsafe`/`implemented_by` are rejected; `native_decide` is reported informationally with actual transitive dependencies inspected. Outputs: `docs/AXIOM_AUDIT.md`, `benchmarks/results/axiom_audit_latest.json`.
* **CI workflows** (`8868cdc`): `lean-core-verification.yml` (push/PR to main + dispatch; official elan installer, warning/error-enforced build, axiom audit, full unittest suite with Mathlib self-skip, report consistency check, five deterministic demos; no LLM server required) and dispatch-only experimental `mathlib-profile.yml` (pinned Mathlib `v4.35.0-rc2` / `06535612` via `lake exe cache get`; not yet executed on GitHub — labeled as such).

## Round 8 Post-Milestone Frozen Benchmark Rerun (2026-12-09)
* **Protocol identity**: the rerun (runner `3092b44`; compiler/harness `3092b44`) reuses the frozen Round 7 suite and runner module verbatim; suite digest `sha256:594dc86e…` and statements digest `sha256:bebf4a64…` re-verified at startup; the frozen round07 tree is recorded unmodified. **480/480 cells**, 909 raw rows, wall 1974.5 s; integrity gate PASSED (0 api errors, 0 statement-check disagreements).
* **Results (frozen → rerun, kernel-verified /40; arms A/B/C/E)**: llama3.1:8b 1→1 / 5→5 / 7→7 / 9→9; qwen3.5:9b 12→10 / 20→20 / 12→8 / 20→21; qwen3.5:4b 1→1 / 0→0 / 6→6 / 3→3. `llama3.1:8b` and `qwen3.5:4b` reproduce bit-identically in all arms; `qwen3.5:9b` exhibits inference backend nondeterminism under fixed sampling controls. Paired exact McNemar: A p=0.625, B p=1, C p=0.289, E p=1 — **no significant paired change in either direction**; no superiority or degradation claimed. Longitudinal record on the frozen development suite; **not** a held-out evaluation. Arms D/F remain explicitly pending with no placeholder numbers.
* **Reporting**: `report_benchmarks.py` round08 manifest family + frozen-vs-rerun longitudinal section (`63da155` + preservation-record validator fix); regenerated `docs/SMALL_MODEL_RESULTS.md` §5, the README auto-generated section, and `benchmarks/plots/round08_post_milestone_full_longitudinal.svg`; `--check` passes (42/42 historical claims + round08 protocol identity).
* **Full-suite verification** (fresh, post-rerun tree): **250/250 OK** (164.5 s; 243 prior tests + 7 Round 8 reporting tests, including the real-run activation test).
