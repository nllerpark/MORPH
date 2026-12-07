# MORPH Round 4 — Formal & Empirical Counterexamples (Guardrails Against Overclaiming)

Every theoretical claim in MORPH Round 4 is paired with explicit counterexamples marking its exact boundary of validity.

## 1. Machine-Checked Formal Counterexamples (Lean 4)

### Counterexample 1: Grammatical Well-Formedness ≠ Logical Validity
- **Lean Proof**: `Morph.Linguistics.grammatical_not_logically_valid` (`src/lean/MorphLambek.lean`)
- **Statement**: `∃ (d : LambekSeq [.rdiv .step .prop, .prop] .step) (ctx : interpCtx _), ¬ interpSeq d ctx`
- **Witness**: `"Therefore False"` (`deriveTherefore`, `(id, (False, ()))`).
- **Lesson**: A sentence can be 100% grammatical in Lambek calculus and well-typed in Montague semantics while asserting a false proposition. Parsing never replaces Lean kernel verification.

### Counterexample 2: Semantic Sufficiency ≠ Logical Provability
- **Lean Proof**: `Morph.Information.sufficiency_not_logical_validity` (`src/lean/MorphInformation.lean`)
- **Statement**: Exact deterministic semantic preservation (`DetSemPreserving`, implying $I(M; X \mid Z) = 0$ and zero Bayes-risk loss) holds for the identity encoder on `False`, yet `¬ Valid False`.
- **Lesson**: Information-theoretic sufficiency guarantees that no semantic information is lost between source and IR; it never turns an invalid proof or false conjecture into a valid theorem.

### Counterexample 3: Unamortized MDL Overhead
- **Lean Proof**: `Morph.Information.mdl_overhead_counterexample` (`src/lean/MorphInformation.lean`)
- **Statement**: Even when per-proof source cost is strictly cheaper ($c_{\mathrm{src}} < c_{\mathrm{tgt}}$), if a large grammar specification $L_{\mathrm{spec}}$ is paid unamortized per query ($N = 1$), total length satisfies $L_{\mathrm{spec}} + c_{\mathrm{src}} > c_{\mathrm{tgt}}$.
- **Empirical Manifestation**: Round 3 Arm B paid ~699 tokens of `MORPH_SOURCE_SPEC.md` per theorem uncached, causing higher input token counts than Direct Lean despite dramatically higher proof success. Round 4 directly resolves this via `COMPACT_MORPH_SPEC` (208 est. tokens, -70.24%).

## 2. Structural & Compiler Counterexamples

### Counterexample 4: Partial Mathematical Division vs Lean Totalized Division
- **Witness**: In Lean 4, `∀ x : ℚ, x / 0 = 0` is provable (`div_zero`), whereas in standard mathematics `x / y` is undefined when `y = 0`.
- **MORPH Mitigation**: `evaluate_ir_attributes` (`src/morph/semantics/attribute_constraints.py`) emits `DIVISION_NONZERO_OBLIGATION` whenever `y != 0` is not entailed by active hypotheses (`test_01_attribute_grammar_partial_vs_totalized_division`).

### Counterexample 5: Quantifier Scope Ambiguity
- **Witness**: `"For every x in Real, x < y for some y in Real."` admits two logically inequivalent readings: $\forall x \exists y (x < y)$ (true) vs $\exists y \forall x (x < y)$ (false).
- **MORPH Mitigation**: `detect_quantifier_ambiguity` enumerates both readings and halts with `QUANTIFIER_SCOPE_AMBIGUITY` (`test_03_ambiguous_scope_rejected_with_multiple_readings`).

### Counterexample 6: Escaping Branch Hypothesis
- **Witness**: In a `Consider two cases: x >= 0` block, citing Case 1's `h_pos` inside Case 2 (`h_neg`) would allow deriving `False` or proving an invalid goal.
- **MORPH Mitigation**: `Morph.Discourse.discharged_hyp_inaccessible` (Lean) + `DISCHARGED_HYPOTHESIS_REFERENCE` (Python DRT engine, `test_05_discharged_hypothesis_rejected`).

### Counterexample 7: Antichain Lower Bound on Peak Live Context
- **Witness**: In `sched_interleaved_3chains`, the final node `final` depends simultaneously on `a2`, `b2`, and `c2`. No valid schedule can achieve `peakLiveContext < 3` because `{a2, b2, c2}` forms a 3-element live cut before `final`.
- **Empirical Observation**: Context-pressure scheduling still cuts *average* live context (`2.143 → 1.714`, -20.0%) while provably preserving the antichain floor on peak live context.
