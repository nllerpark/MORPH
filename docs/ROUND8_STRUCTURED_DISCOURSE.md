# Round 8 M2 — Structured Case Analysis & Induction (OB-R6-02 Discharge)

**Date**: 2026-12-08 · **Milestone**: M2 of Round 8 · **Obligation**: OB-R6-02
**Test suite**: 136/136 OK (24 new Round 8 M2 tests) · **Lean**: unchanged 18 modules / 38 jobs (no new metatheorems — see §7)

## 1. Obligation

OB-R6-02 (Round 6): decompiled `Classical.byCases`/case-split branches were
disclosed via derivation notes but not emitted as explicit controlled discourse
structures, and the `Nat.rec` decoder emitted **fabricated placeholder branches**
("Base case n = 0 holds" / "Inductive step k → k + 1 holds using IH") labeled
`EXACT_TRACE_RECONSTRUCTION` while ignoring the actual recursor arguments —
dishonest by construction. M2 replaces both with genuine, kernel-verified
structures or honest disclosure.

## 2. M2a — Case-split discourse emission

**Mechanism** (`src/morph/reverse/proof_term_decoder.py`,
`src/morph/linguistics/discourse_generation.py`):

- The decoded `Classical.byCases` / `Decidable.byCases` / `dite` node carries its
  condition as a machine-checked `case_condition: PropExpr` (decoded from the
  actual condition argument, never prose-scraped from a branch label).
- The discourse generator emits, when the condition and conclusion are available:

  ```
  Consider two cases: <cond>.
  Case 1 (h_pos):
  Since h_pos, h_case1: <goal>.
  Case 2 (h_neg):
  Since h_neg, h_case2: <goal>.
  ```

- The emitted lines re-parse through the forward Lambek+DRT frontend to the same
  condition; the rich parser's else-hypothesis is always `¬cond`, and the
  `DISCHARGED_HYPOTHESIS_REFERENCE` integrity gate applies unchanged (a branch
  may only cite hypotheses active in its scope).
- **Branch-internal traces are deliberately not rendered**: they carry no
  `prop_ast`, so collapsing them into re-derived branch obligations is the honest
  statement-level increment. Each `Since …` line is a kernel-checkable obligation
  the forward `auto` closer must re-prove.
- `case_condition` is propagated through certified exposition compression
  (`_compress_scope` branch-bearing reconstruction path).

**Metatheory backing** (existing, no new metatheorems):
`Morph.Metatheory.scoped_case_split_sound` (both branches derive the goal under
`cond`/`¬cond` ⇒ goal holds unconditionally) and `Morph.Metatheory.scope_weakening`.

**Kernel verification**: `struct_04_case_sign` — `ROUND_TRIP_VERIFIED`,
`justification_complete=True`, no unresolved obligations.

## 3. M2b — Genuine `Nat.rec` induction decoding

### 3.1 Capture-avoiding named substitution (`src/morph/semantics/substitution.py`)

New semantic-level engine: `subst_expr` / `subst_prop` compute
`expr[x := e]` / `prop[x := e]` with:

1. **Capture avoidance**: a quantifier/lambda/finite-sum binder whose variable
   would capture a free variable of the replacement is renamed to a
   deterministic fresh name before recursing (alpha-equivalence preserved).
2. **Shadowing**: occurrences of the substituted name under a same-named binder
   stay bound (no capture of the substituted name itself).
3. **Explicit refusal**: `MathType` structures are not traversed by named
   substitution; if a binder type mentions the substituted name (word-boundary
   scan of `render_ir()`), the engine raises `SubstitutionUnsupported` — callers
   fall back to disclosure, never to a silently wrong instance.

### 3.2 Motive-instance decoding (`_decode_induction_certificate`)

For `Nat.rec` / `Nat.recOn` / `Nat.brecOn` / `Nat.casesOn`, the decoder:

1. identifies motive / base / step / target by shape (`Nat.rec`: motive-first;
   `recOn`/`brecOn`: target-first; 4 arguments required);
2. resolves the **induction variable** from the recursor target (`bvar i` →
   ambient binder context `ctx[i]`);
3. decodes the motive body with a fresh motive-binder name and computes the
   faithful beta-instances `motive 0`, `motive k`, `motive (k + 1)` by
   capture-avoiding substitution;
4. chooses fresh successor/IH names under collision (ambient context ∨ motive
   free variables);
5. applies the **motive-is-goal gate**: the motive instance at the induction
   variable must be *syntactically* the decoded theorem conclusion
   (`motive_is_goal`). Definitionally-equal-but-syntactically-different motives
   conservatively fall through to the note path — the Lean kernel remains the
   final arbiter;
6. refuses (honest `PARTIAL_EXPLANATION` disclosure, **no branches**) when the
   shape is unrecognizable, the target is not a resolvable local, the motive is
   not a lambda, the motive body decodes opaquely, or substitution is
   unsupported. **The fabricated placeholder branches are removed.**

The decoded `InductionCertificate` (induction variable, base/IH/step props,
fresh names, motive head, motive-is-goal flag) is carried on the `DerivStep`,
propagated through compression, and consumed by the discourse generator.

### 3.3 Induction discourse emission

When `induction_data` is present, `motive_is_goal` holds, and the
**data-consistency integrity gate** passes (substituting `k := k + 1` into the
IH proposition reproduces the step proposition, and `k := 0` reproduces the base
proposition — catching any corruption of the motive data):

```
By induction on <n>:
Base case: <motive 0>.
Inductive step (k, ih): <motive (k + 1)>.
```

The forward frontend lowers this to `induction <n> with | zero => … | succ k ih => …`
with custom successor/IH names flowing through the IR (`InductionNode.ind_var` /
`.ih_name`); each branch obligation is re-proved by the `auto` closer and
kernel-checked. Branch sub-traces (base `rfl`, step lemma applications) are
genuinely decoded into the derivation record (prose), never fabricated.

**Honesty fix**: hand-written `rfl` proof terms now decode as definitional-equality
steps (previously mislabeled as theorem references to `rfl`).

## 4. Kernel verification (actual Lean 4, `lean-core` profile)

| Target | Statement | Structure | Round-trip | Justified | Obligations |
|---|---|---|---|---|---|
| `struct_04_case_sign` | `(x ≥ 0) ∨ (x < 0)` | case split | PROVED | yes | none |
| `struct_06_ind_add_zero` | `n + 0 = n` | induction | PROVED | yes | none |
| `struct_07_ind_zero_add` | `0 + n = n` | induction | PROVED | yes | none |
| `struct_05_nested_cases` | conjunction of two cross-theorem subproofs | (none) | PROVED | no (honest note) | `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` |

Emitted Lean for `struct_06_ind_add_zero` (genuine recursor, not a template):

```lean
theorem struct_06_ind_add_zero (n : Nat) : ((n + 0) = n) := by
  induction n with
  | zero =>
    have h_base_1 : ((0 + 0) = 0) := by grind
    exact h_base_1
  | succ k ih =>
    have h_step_2 : (((k + 1) + 0) = (k + 1)) := by grind
    exact h_step_2
```

The 10 Round 5 round-trip targets were re-verified unchanged (10/10
`ROUND_TRIP_VERIFIED`; `benchmarks/round8_roundtrip_results.json` preserved from
M1). Full suite: **136/136 OK**.

## 5. Adversarial verification

- **Variable capture**: quantifier/lambda capture-avoidance unit tests; the
  substitution engine renames colliding binders deterministically.
- **Corrupted motive data**: mutating the IH/base/step proposition breaks the
  consistency gate → no chain, honest note (generator-level tests).
- **Motive ≠ goal**: syntactic gate refuses goal-family discourse; the kernel
  would additionally reject any mismatched emitted `induction` (branch
  obligations are `exact`-closed against the elaborated motive).
- **Name collision**: ambient `k`/`ih` force fresh names; emitted discourse uses
  them and re-parses cleanly.
- **Inaccessible-hypothesis citation**: the case-split chain cites only
  `h_pos`/`h_neg`/branch facts; the rich parser's discharge gate rejects
  everything else (unchanged, exercised by the Round 4/6 suites).
- **Vacuous discourse**: `struct_05` demonstrates the honest fallback — a
  kernel-proved theorem whose derivation is not expressed as discourse records
  `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` and `justification_complete=False`.
- **Unrecognizable recursor shapes**: arity/shape/target/motive failures yield
  `PARTIAL_EXPLANATION` disclosure with zero claimed branch propositions.

## 6. Labeling policy

- Case-split and induction **structure** is `EXACT_TRACE_RECONSTRUCTION` when the
  recursor node and its arguments are genuinely recovered (the byCases/Nat.rec
  node itself is the trace).
- Branch/step **conclusions** are statement-level obligations re-derived and
  kernel-verified by the forward closer — not recoveries of internal tactic
  histories. This matches the M1 policy: a certified reconstructed derivation is
  not misrepresented as an exact recovery of the original proof.
- Anything not genuinely recovered is disclosed (`PARTIAL_EXPLANATION` + note),
  never fabricated.

## 7. Why no new Lean metatheorems

The soundness of structural induction **is** the Lean kernel's `Nat.rec`; a
MORPH-side "induction metatheorem" would restate the recursor and add no
guarantee the kernel does not already enforce. MORPH's actual contribution is the
faithful extraction of motive instances (Python, deterministic, capture-avoiding)
plus the two integrity gates; the emitted `induction` proof is kernel-verified
per declaration. Case-split composition remains backed by the existing
`scoped_case_split_sound` / `scope_weakening`. This follows the Round 6
non-goal discipline: no abstract metatheorems beyond those mechanizing shipped
compiler dependencies.

## 8. Limitations & open follow-ups

- **`struct_05_nested_cases`** (And.intro of two cross-theorem subproofs) keeps
  the honest note path; expressing conjunction-of-referenced-subproofs discourse
  touches cross-theorem dependency resolution (M4 territory).
- **Disjunction elimination** (`Or.elim` with branches `(P, Q)` rather than
  `(P, ¬P)`) is decoded structurally but the `Consider two cases` grammar
  expresses complementary cases only; a disjunction-specific discourse frame is
  future work.
- **Strong induction / well-founded recursion** (`Nat.strongRecOn`,
  `WellFounded.fix`) are not in the recursor family; they will disclose honestly.
- **Motive-is-goal is syntactic**: definitionally-equal motives fall through to
  the note path (conservative by design).
- **`MathType` substitution** is not traversed; binder types mentioning the
  substituted name raise `SubstitutionUnsupported` (disclosure fallback).

## 9. Reproduction

```bash
# full suite (136 tests, includes 4 kernel round trips)
python3 -m unittest discover -s tests -p "test_*.py"

# M2-only suite
python3 -m unittest tests.test_round8_structured_discourse -v

# M1 round-trip re-verification (10 targets)
python3 benchmarks/round8_roundtrip_verification.py
```
