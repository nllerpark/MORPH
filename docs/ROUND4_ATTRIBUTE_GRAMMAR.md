# MORPH Round 4 — Attribute Grammar & Semantic Constraint Propagation

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphDiscourse.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/semantics/attribute_constraints.py`)

## 1. Formal Attribute Tuple

Every IR node $v$ receives an attribute record `NodeAttributes`:
$$\mathrm{Attr}(v) = (\text{type},\; \text{context},\; \text{proposition},\; \text{dependencies},\; \text{constraints},\; \text{obligations})$$
combining:
- **Inherited attributes**: lexical variable-type map, active hypothesis list, active proposition set (extended locally by implication antecedents `P` when checking `P -> Q`, and by branch conditions `C` / `¬C` inside `CaseSplitNode`), and scope ID.
- **Synthesized attributes**: inferred expression types, partial-operation domain constraints, matrix/operator/limit constraints, dependency lists, and explicit `ProofObligation` records.

## 2. Partial Mathematical Operations vs Totalized Lean Operations

A pervasive semantic hazard in formalization is that Lean totalizes partial operations (`x / 0 = 0` in `ℚ`/`ℝ`, `3 - 5 = 0` in `ℕ`), whereas ordinary mathematics treats division by zero as undefined.

**`VERIFIED THEOREM` (`Morph.Discourse.attr_div_sound` in `src/lean/MorphDiscourse.lean`)**:
Under the attribute constraint `b ≠ 0`, Lean's totalized division agrees exactly with partial mathematical division (`partialDiv a b = some (a / b)`).

**Executable Propagation (`src/morph/semantics/attribute_constraints.py`)**:
1. For every `BinOp("div", a, b)`, `_is_known_nonzero(b, active_props)` checks whether `b` is a nonzero literal, a sum of positive + nonnegative terms (`x^2 + 1`), or guarded by an active hypothesis (`b != 0`, `b > 0`, `b < 0`, `¬(b = 0)`).
2. If unguarded, MORPH synthesizes `ProofObligation(b != 0)` and emits `DIVISION_NONZERO_OBLIGATION` with a source-level mathematical repair hint.
3. Also synthesizes domain constraints for:
   - Natural subtraction (`nat_sub_domain(b <= a)`)
   - Matrix dimension/element agreement (`matrix_dim_match`, `MATRIX_ELEMENT_TYPE_MISMATCH`)
   - Matrix/Hilbert operator domains (`det`, `tr` require `Mat2`; `OPERATOR_DOMAIN_MISMATCH` on scalars)
   - Set membership codomain (`SET_MEMBERSHIP_DOMAIN_ERROR`)
   - Limit & continuity topology (`tendsto_at_top`, `continuous`, `is_symmetric`)
   - Theorem applicability arity (`theorem_applicability`)

## 3. Causal Ablation Verification (`benchmarks/round4_ablation_results.json`)

| Case | Expected Behavior | Attribute Grammar ON | Attribute Grammar OFF |
|------|------------------|----------------------|-----------------------|
| `unchecked_partial_div` (`x / y` without `y != 0`) | Emit `DIVISION_NONZERO_OBLIGATION` | Detected (4 obligations) | Missed |
| `guarded_partial_div` (`y != 0` assumed) | Clean (0 division obligations) | Clean | Clean |
| `operator_domain_det_scalar` (`det(x : Int)`) | Reject domain mismatch | Rejected | Rejected (typechecker) |
| **Total** | **3** | **3/3 (100%)** | **2/3 (66.7%)** |
