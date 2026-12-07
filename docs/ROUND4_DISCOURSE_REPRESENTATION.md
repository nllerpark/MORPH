# MORPH Round 4 — Discourse Representation Theory (DRT)

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphDiscourse.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/linguistics/discourse_context.py`)

## 1. Formal Discourse State `D = (U, C, H, B, E, O)`

Defined in `Morph.Discourse.DRS` (`src/lean/MorphDiscourse.lean`) and implemented in `DiscourseRepresentation` (`src/morph/linguistics/discourse_context.py`):
- **U**: Introduced entities (binders + local definitions) tagged with `(name, type, scopeId, role)`
- **C**: Active domain & typeclass constraints
- **H**: Hypotheses `(name, prop, scopeId, discharged)`
- **B**: Lexical scope / branch stack (`root`, `case_then`, `case_else`, `ind_base`, `ind_step`)
- **E**: Established facts `(name, prop, scopeId, rule, theoremRef, deps, discharged)`
- **O**: Unresolved proof obligations (WLOG symmetry obligations, limit-passage obligations, unresolved anaphora, scope ambiguities)

## 2. Machine-Checked Discourse Invariants (`src/lean/MorphDiscourse.lean`)

Verified with zero `sorry` and zero custom axioms:
- **`VERIFIED THEOREM` (`introEntity_preserves_wf`)**: Introducing an entity in an active scope preserves `DRSWellFormed`.
- **`VERIFIED THEOREM` (`introAssumption_preserves_wf`)**: Introducing a hypothesis in an active scope preserves `DRSWellFormed`.
- **`VERIFIED THEOREM` (`deriveEstablished_preserves_wf`)**: Deriving an established fact from accessible active hypotheses/facts preserves `DRSWellFormed`.
- **`VERIFIED THEOREM` (`discharged_hyp_inaccessible`)**: After a branch closes and its hypotheses are discharged, any attempt to reference a discharged hypothesis is provably inaccessible (`¬ accessibleHyp D name`).

## 3. Supported Anaphoric & Multi-Paragraph Resolution

Implemented in `DiscourseRepresentation.resolve_anaphor` and verified end-to-end against Lean 4 in `tests/test_round4_linguistics.py` and `benchmarks/round4_ablation.py`:

| Discourse Phrase | Resolution Rule | Soundness Guard |
|------------------|-----------------|-----------------|
| `the preceding / previous inequality` | Most recent active `<, <=, >, >=` in `E ∪ H` | Active non-discharged scope only |
| `the previous / preceding assumption` | Most recent active hypothesis in `H` | Active non-discharged scope only |
| `the preceding lemma / result / above decomposition` | Most recent active fact in `E` | Active non-discharged scope only |
| `the same argument` | Inherits inference rule / theorem ref of preceding active step | Re-verified by Lean kernel |
| `in the second case` / `the complementary case` | Discharges Case 1 scope; activates negative branch `¬C` | Prevents Case 1 hypotheses leaking into Case 2 |
| `this operator / function / matrix / variable` | Most recent compatible entity in active `U` | Type-role checked |
| `Without loss of generality, assume P` | Emits explicit `UNPROVEN_WLOG_OBLIGATION` in `O` | Never silently assumed |
| `Passing to the limit, P` | Emits explicit `LIMIT_PASSAGE_OBLIGATION` in `O` | Never silently assumed |

**Causal Ablation Measurement (`benchmarks/round4_ablation_results.json`)**: On the 6-case discourse ablation corpus (4 positive anaphora/case proofs + 2 negative ambiguity/discharged-hypothesis traps), Round 4 Lambek+DRT passed **6/6 (100%)** vs Legacy Round 1 pattern discourse **0/6 (0%)**.
