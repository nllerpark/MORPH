# MORPH Formal Proof & Gap Ledger (2026-12-19)

This ledger audits MORPH's Lean 4 formal metatheory (`src/lean/`, **32 modules**,
**467 audited top-level `theorem` declarations**) against the actual production
Python compiler/decompiler pipeline (`src/morph/`). It explicitly separates:

1. **Production-invoked verified Lean executables (zero Python serializer in forward trust boundary)**:
   - **Forward certified `Int`/`Prop` fragment (direct raw source)**: `MorphCompiler.compile_and_verify`
     invokes `src/morph/passes/lean_translation_bridge.py` → `MorphRawSourceParser.lean`
     (`Morph.RawSource.certifyRawSourceToJson`, backed by `certifyRawSource_sound`,
     `certifyRawSource_binds_parsed_source`, and `certifyRawSource_preserves_parsed_statement`).
     Python passes the **exact unmodified raw `proof_source` string** directly to
     Lean (no Python AST/JSON serializer and no `partial def Json.parse` in the
     certified forward parsing/checking trust boundary).
   - **Forward certified `Nat` (`\mathbb{N}`) fragment with exact truncated subtraction**:
     `MorphCompiler.compile_and_verify` invokes `MorphNatArithmetic.lean`
     (`Morph.NatArith.certifyRawNatSourceToJson`, backed by `certifyRawNatSource_sound`,
     `natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, and `natSub_differs_from_intSub`)
     directly on unmodified raw `\mathbb{N}` TeX source, preventing unsound `Int`-style
     subtraction cancellation without order guards.
   - **Universal symbolic encode/parse roundtrip (`MorphSymbolicRoundtrip.lean`)**:
     proves **`∀ w : DecodedForwardWire, CanonicalWireWF w → parseCanonicalSource (encodeCanonicalSource w) = some w`**
     over an explicit, non-tautological structural predicate `CanonicalWireWF`
     (with compositional suffix lemmas for identifiers, base-10 `Nat`/`Int`,
     arbitrary-depth expressions/propositions/rules/steps/lists, acceptance soundness
     `certifyCanonicalSource_sound`, and constructive non-vacuity proofs across
     Python, TeX, and experimental Discourse).
   - **Reverse closed `Nat`/`Fin`/`Pi` wire**: `src/morph/reverse/dependent_nat_bridge.py`
     invokes `MorphSerializedWire.certifyClosedWireWithBinding` (backed by
     `certificate_source_semantics`).
2. **Mechanically proved Lean 4 theorems** on abstract models or the verified
   Lean executable references vs. **unverified Python fallback paths**
   (`translation_boundary = "unverified_python_compiler_kernel_checked"`)
   checked by deterministic & differential tests (tests provide empirical
   correspondence evidence only and do **not** constitute a mechanized refinement proof).
3. **Open formal obligations** that remain unproved.

- **Latest timestamped axiom audit**: [AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md)
  (`467/467` declarations across `32` modules; transitive axioms `⊆ {propext, Quot.sound, Classical.choice}`;
  `0` `sorry`, `0` `admit`, `0` custom axioms, `0` `unsafe`/`implemented_by`).
  All prior audits ([AXIOM_AUDIT.md](AXIOM_AUDIT.md), [AXIOM_AUDIT_20261219.md](AXIOM_AUDIT_20261219.md),
  [AXIOM_AUDIT_20261219_raw_source.md](AXIOM_AUDIT_20261219_raw_source.md)) are preserved untouched.
- **Full deterministic regression suite (`422/422` passed, `0` failed, `0` errors, `0` skipped)**:
  - Command: `PYTHONPATH=src MORPH_LEAN_WORKSPACE=/private/tmp/morph-mathlib-isolated PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s tests -p 'test_*.py' -v`
  - Duration: `2362.87s`; saved log: `.morph_cache/formal_closure_20261219/full_regression_422.log` (`sha256: e4e11cb4a66c9ea531cd9bfac8d4033c185703a5ce5fd60f079978dbde8758a1`).
  - Prior `420/420` log preserved untouched at `.morph_cache/formal_closure_20261219/full_regression_420.log` (`sha256: d8a6be5b01d31970ebf69119e602e0f5773a40278c43cb059cb1415598a76dfc`).
  - Includes `tests/test_verified_translation_bridge.py` (`11/11` OK: Python scoped imp,
    TeX `T43` anonymous `Since`, TeX `|a - b| >= 0`, experimental Discourse MP,
    `Nat` truncated subtraction `a ≤ b → a - b = 0`, and guarded cancellation
    `b ≤ a → (a - b) + b = a` all verified via `verified_lean_executable` from raw
    source; `4/4` `encodeRawSource >>= parseRawSource` Lean `#eval` roundtrips;
    ambiguous `|a + |b||`, false `NEG_02`, unguarded `Nat` cancellation
    `(a - b) + b = a`, unsupported `\mathbb{R}`, malformed Python, unknown frontend,
    and tampered wire JSON all rejected fail-closed; out-of-fragment theorem preserved
    under `unverified_python_compiler_kernel_checked`).

---

## 1. Component-by-Component Proof & Gap Matrix

| Pipeline Component | Proved Lean 4 Theorems (Exact Names & Scope) | Production Python Correspondence | Remaining Unproved Formal Obligations (Gaps) |
|---|---|---|---|
| **Universal Symbolic Roundtrip & Certified `Nat` Arithmetic** (`src/lean/MorphSymbolicRoundtrip.lean`, `src/lean/MorphNatArithmetic.lean`, `src/morph/passes/lean_translation_bridge.py`) | **`MorphSymbolicRoundtrip.lean`** (`21` theorems): **`parseCanonicalSource_encodeCanonicalSource`** (universal `∀ w, CanonicalWireWF w → parse (encode w) = some w`), compositional suffix lemmas (`parseIdent_append`, `parseNat_encodeNat_append`, `parseInt_encodeInt_append`, `parseCanonExpr_encodeCanonExpr_append`, `parseCanonProp_encodeCanonProp_append`, `parseCanonRule_encodeCanonRule_append`, `parseItemList_encodeItemList_append`, `parseCanonStep_encodeCanonStep_append`), `certifyCanonicalSource_sound`, `certifyCanonicalSource_encode_ok`, and constructive non-vacuity (`nonvacuous_wf_{python_scoped_imp,tex_abs_nonneg,discourse_mp}`). **`MorphNatArithmetic.lean`** (`13` theorems): `natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, `natSub_differs_from_intSub`, `normalizeNatRel_preserves_semantics`, `checkNatRule_sound`, `checkNatSteps_sound`, `checkNatTheorem_sound`, **`certifyRawNatSource_sound`**, `nonvacuous_nat_{trunc_sub_zero,sub_add_cancel}`, `adversarial_nat_rejects_unguarded_sub_cancel`, `sampleNatFalseUnguardedCancel_semantically_false`. | **Direct raw-source `Nat` executable invoked in production** (`MorphCompiler.compile_and_verify` → `certify_raw_nat_source_in_lean` → `Morph.NatArith.certifyRawNatSourceToJson`), verified end-to-end in `tests/test_verified_translation_bridge.py` (`11/11` OK). `MorphSymbolicRoundtrip` proves universal roundtrip for the canonical parenthesized grammar `encodeCanonicalSource`/`parseCanonicalSource` (distinct from the surface TeX/Python/Discourse human-syntax parser `parseRawSource`, which is verified by `certifyRawSource_sound` + concrete `#eval` roundtrips). | Universal symbolic roundtrip is proved for the canonical grammar (`parseCanonicalSource ∘ encodeCanonicalSource = some`), not yet for arbitrary whitespace/precedence variations of human surface TeX/Python syntax (`parseRawSource`). `Nat` certified rules currently cover `exactHyp`, `truncSubZero`, `subAddCancel`, `addComm`, `leTrans`; nonlinear `Nat` polynomials and induction remain under `unverified_python_compiler_kernel_checked`. |
| **Production Forward Raw-Source Boundary** (`src/morph/passes/lean_translation_bridge.py`, `src/morph/pipeline.py`, `src/lean/MorphRawSourceParser.lean`, `src/lean/MorphForwardWire.lean`) | **`MorphRawSourceParser.lean`** (`15` theorems): `certifyRawSource_binds_parsed_source`, `certifyRawSource_preserves_parsed_statement`, **`certifyRawSource_sound`**, `lexTexRawChars_{abs_diff_sound,encode_roundtrip_abs_diff,lvert_nested_sound}`, `lexTexRawChars_rejects_{ambiguous_nested_bar,float_literal,unknown_macro,implicit_product}`, `certifyRawSource_rejects_raw_unknown_frontend`, `encodeRawSource_{python,tex_t43,tex_abs,discourse_mp}_nonempty`. **`MorphForwardWire.lean`** (`12` theorems): `certifyDecodedWire_checks_exact_core`, `certifyDecodedWire_preserves_source_statement`, **`certifyForwardWire_sound`**, 4 kernel-checked non-vacuity witnesses and 3 fail-closed rejections. | **Direct raw-source Lean executable invoked in production** (`MorphCompiler.compile_and_verify`): passes the **exact unmodified raw `proof_source`** directly to Lean (`certifyRawSourceToJson`), bypassing Python's parser, `ProofIR`, JSON serializer, and `emit_lean`. Lean lexes, parses, checks, and emits `emitted_lean4` (`translation_boundary = "verified_lean_executable"`), which is then independently verified by the Lean 4 kernel (`9/9` tests in `tests/test_verified_translation_bridge.py`). | Subprocess IPC transport passing `(frontend, raw_source)` to `lake env lean --stdin` and reading JSON output remains external to Lean. Full-theorem `encodeRawSource >>= parseRawSource` roundtrips are evaluated in Lean (`#eval`, `4/4` `true`), while a universal symbolic roundtrip theorem over arbitrary strings remains an open formal obligation. Outside the certified `Int`/`Prop` raw-source fragment (`Real`, `Rat`, `Nat`, nonlinear `^`, `\frac`, `induction`, `case_split`, separate `statement_source`), the bridge fails closed and falls back to `unverified_python_compiler_kernel_checked`. |
| **TeX Frontend** (`src/morph/frontends/tex_frontend.py`) | **`MorphExecutableRefinement.lean`**: `parseTexExpr_abs_diff_sound`, `parseTexExpr_abs_diff_nonneg`, `parseTexExpr_explicit_lvert_nested_sound`, `parseTexExpr_rejects_{empty,unclosed,nested_raw,adjacent,post_operand}_bar`, `tex_rel_ge_normalizes_to_le`, `normalizeRel_preserves_semantics`, `normalizeRel_idempotent`, `tex_lowering_preserves_statement_semantics`, `tex_pipeline_sound`, `nonvacuous_tex_anon_since_T43`, `nonvacuous_tex_abs_nonneg`, `nonvacuous_rejects_false_neg02`, `sampleNeg02_semantically_false`. | **Unverified Python implementation**, checked against the verified Lean executable reference via differential tests (`tests/test_executable_refinement_differential.py`: positive `|a - b|`, nested `\lvert ... \rvert`, and all 5 adversarial ambiguous raw-bar rejections) plus `tests/test_tex_abs_syntax.py` and `tests/test_tex_logical_aliases.py`. | No mechanized refinement proof from Python string tokenizer/recursive-descent parser (`tokenize_tex`, `_tex_convert_fragment`, `parse_tex_statement`) to `MorphExecutableRefinement.parseTexExpr`. Implicit multiplication (`2ab`), `\frac`, `\sum`, and `\mathbb{R}`/`\mathbb{Q}` casts are tested, not formally proved. |
| **Anonymous `Since` & Proof-Step Desugaring** (`discourse_frontend.py`, shared by TeX `\begin{proof}`) | **`MorphExecutableRefinement.lean`**: `freshFallbackName_not_mem`, `freshSinceNameAux_not_mem`, `freshSinceName_not_mem`, `desugarSteps_length`, `desugarSteps_preserves_props`, `desugarSteps_preserves_explicit_names`, `desugarSteps_anon_names_fresh`, `desugarSteps_preserves_proof_semantics`. | **Unverified Python implementation** (`_split_anonymous_since`, `fresh("h_since")` in `discourse_frontend.py`), checked via differential collision-avoidance tests (`test_anonymous_since_hygiene_and_collision_avoidance_agreement`) and `tests/test_anonymous_since_syntax.py`. | No mechanized proof that Python's regex `reserved_names` scanner and `while` loop refine `freshSinceName` on arbitrary Unicode/nested-block inputs. |
| **Python Frontend** (`src/morph/frontends/python_frontend.py`) | **`MorphExecutableRefinement.lean`**: `python_lowering_preserves_goal`, `python_pipeline_sound`, `nonvacuous_python_scoped_imp`. **`MorphScopedLogic.lean`**: `base_sequent_derivability_iff`, `conservative_roundtrip`, `extension_roundtrip`, `embed_preserves_variable_trace`. **`MorphIndependentAudit.lean`**: `prop_semantics_collapses_projections`, `type_semantics_distinguishes_projections`, `compile_embed`, `embed_observational_iff`. | **Unverified Python implementation** (`PythonMathParser` over CPython `ast.parse`), checked via differential tests (`tests/test_executable_refinement_differential.py`) and Python frontend unit/integration tests. | No mechanized refinement proof from CPython `ast.AST` lowering (`with assume`, `if`/`else` case splits, `for` induction, `have`, `return`) to `CoreTheorem`. |
| **Experimental Discourse Frontend** (`src/morph/frontends/discourse_frontend.py`) | **`MorphExecutableRefinement.lean`**: `discourse_pipeline_sound`, `nonvacuous_discourse_scoped`. **`MorphLambek.lean`**: `compile_preserves_id`, `compositionality_ldiv`, `compositionality_rdiv`, `grammatical_not_logically_valid`. **`MorphDiscourse.lean`**: `emptyDRS_wf`, `introAssumption_preserves_wf`, `discharged_hyp_inaccessible`, `transduceProp_preserves_denotation`. | **Experimental at language/structural design level**; unverified Python regex/line parser checked by differential tests and discourse unit tests. | Controlled fragment only (not unrestricted natural language). No mechanized refinement proof between `parse_discourse` and `MorphLambek`/`MorphDiscourse`/`MorphExecutableRefinement`. |
| **Shared Core IR, Scheduling & Emitter** (`ast_nodes.py`, `ir.py`, `passes/lowering.py`, `passes/dependency.py`, `backend/lean_emitter.py`) | **`MorphExecutableRefinement.lean`**: `checkRule_sound`, `checkSteps_sound`, `checkCoreTheorem_sound`, `emitLeanTarget_preserves_statement`, `frontend_equivalence_on_shared_core`. **`MorphMetatheory.lean`**: `morphed_type_soundness`, `statement_preservation`, `frontend_independence`, `validBlock_sound`, `scoped_case_split_sound`. **`MorphScheduling.lean`**: `exists_admissible_schedule`, `global_scheduling_invariance`, `scoped_block_scheduling_invariance`. | **Unverified Python emitter** (`lean_emitter.py`); safety relies on **independent Lean 4 kernel checking** of emitted files + external exact-statement audit (`audit_elaborated_lean_type` / `verify_statement_preservation`). `MorphRuntime.lean` lemmas are directly imported by emitted `lean-core` proofs. | No mechanized proof that Python `emit_lean` string generation refines `emitLeanTarget` or preserves semantics without kernel replay. Tactic dispatch (`ring`, `nlinarith`, `omega`, `field_simp`, `positivity`) is discharged by Lean's kernel at verification time, not proved complete. |
| **Reverse Decompiler & Serialized Wire** (`src/morph/reverse/`) | **`MorphSerializedWire.lean`**: `certificate_binds_checked_pipeline`, `decodeNat_source_semantics`, `interpretSerializedSource_of_accepted`, **`certificate_source_semantics`**, `compileNatNode_sound`, `certificate_nat_sound`. **`MorphNatWireRoundtrip.lean`**: `compileNatNode_complete`, `certifyClosedNat_complete`, `targetNat_roundtrip`, `sourceNat_roundtrip`, `decodeNat_preserves_uses`. **`MorphDependentExtension.lean`**: `sigma_sections_equivalence`, `subtype_sections_equivalence`, `subtype_proof_irrelevance`. **`MorphReverseSemantics.lean`**: `decodeLeanExpr_sound`, `reverse_statement_soundness`, `unsupported_never_approximated`. | **Direct Lean invocation in production** for closed `Nat`/`Fin`/`Pi`: `src/morph/reverse/dependent_nat_bridge.py` calls `MorphSerializedWire.certifyClosedWireWithBinding` in Lean. Other reverse paths (`expression_decoder.py`, `reverse_pipeline.py`) are unverified Python checked by tests and opt-in kernel replay. | `Σ`/subtypes, general matrices/tensors beyond `2×2` `MorphMatrixCert`, topology (`Set`/`Filter.Tendsto`), and `List`/pair projections remain outside executable forward support and carry explicit hazard flags until kernel-replayed. |
| **5-Stage Certificate Boundary** (`pipeline.py`, `passes/statement_check.py`, `backend/verifier.py`) | **`MorphExecutableRefinement.lean`**: **`certificate_boundary_sound`** (clean kernel acceptance + independent statement equivalence ⇒ target validity), plus three non-tautology counterexample separations: **`syntax_and_ir_alone_not_sound`**, **`drifted_statement_cert_not_sound`**, **`dirty_axiom_cert_not_sound`**. **`MorphCertValidator.lean`**: `validateExprCert_sound`, `validatePropCert_sound`, `validateStmtCert_sound`. | Runtime enforcement in `pipeline.py` requires `PROVED` (Lean kernel exit 0), exact statement preservation check, and clean axiom audit (`⊆ {propext, Classical.choice, Quot.sound}`). | Soundness of the overall runtime pipeline ultimately rests on the Lean 4 kernel, pinned Mathlib environment, and correct execution of the external statement-equivalence & axiom-audit checks in `verifier.py` / `statement_check.py` (which are Python-implemented and tested, not mechanized in Lean). |

---

## 2. Explicit Scope Boundaries (No Tautological Claims)

1. **Lean executable reference ≠ Python refinement proof**: `MorphExecutableRefinement.lean`
   proves strong, nonvacuous theorems about its own total executable Lean
   functions (`parseTexExpr`, `freshSinceName`, `desugarSteps`, `lowerPython`,
   `lowerTex`, `lowerDiscourse`, `checkCoreTheorem`, `emitLeanTarget`).
   `tests/test_executable_refinement_differential.py` verifies agreement between
   this Lean reference and the production Python frontends on concrete positive
   and adversarial cases, but **testing does not prove refinement**.
2. **Non-tautological certificate boundary**: `certificate_boundary_sound`
   explicitly parameterizes `KernelSoundModel` and `StatementEquiv` rather
   than assuming compiler correctness, and the three separation theorems
   (`syntax_and_ir_alone_not_sound`, `drifted_statement_cert_not_sound`,
   `dirty_axiom_cert_not_sound`) prove via concrete counterexamples that none of
   those gates can be omitted without breaking soundness.
3. **Non-vacuity**: `nonvacuous_python_scoped_imp`,
   `nonvacuous_tex_anon_since_T43`, `nonvacuous_tex_abs_nonneg`,
   `nonvacuous_discourse_scoped`, `nonvacuous_rejects_false_neg02`, and
   `sampleNeg02_semantically_false` prove that the executable checker both
   accepts genuine multi-step proofs and rejects semantically false statements.
