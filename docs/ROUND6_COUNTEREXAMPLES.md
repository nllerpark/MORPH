# MORPH Round 6 — Counterexamples & Adversarial Results

**Epistemic Status**: `MIXED` — each item is labeled `KERNEL` (mechanized Lean 4
counterexample), `REPRODUCED` (defect reproduced by actual run before the fix),
or `REGRESSION-TESTED` (executable test in `tests/`). All items exercise actual
failure modes; none is a strawman.

---

## 1. KERNEL — J3: the structural fragment gate is necessary

`Morph.Just.loose_fragment_not_inferential` (`src/lean/MorphJustification.lean`):

> ∃ (x y z : Int), 0 ≤ (x − y)² ∧ ¬(2x ≤ y² + z²)  — witnessed by x=5, y=z=1.

The loose substring-style gate would have attached the premise `0 ≤ (5−1)² = 16`
(true) to the goal `2·5 ≤ 1² + 1²` (false), presenting a derivation whose
conclusion does not follow from its premises. This is a **fabricated-derivation
counterexample** against the pre-Round-6 heuristic, now kernel-verified and
structurally prevented (test_03).

Axioms: `[propext, Classical.choice, Quot.sound]` (actual kernel audit).

## 2. REPRODUCED — vacuous QED exposition (pre-fix `elem_07_am_gm_2`)

Actual pre-fix generated controlled discourse (reproduced during the Round 6
baseline audit):

```
Theorem elem_07_am_gm_2:
Let a, b in Real.
Goal: ((2 * a) * b) <= ((a ^ 2) + (b ^ 2)).
Therefore ((2 * a) * b) <= ((a ^ 2) + (b ^ 2)).
QED.
```

A `QED.` closing with **zero justification steps** — the mission §5 anti-pattern
("do not present opaque theorem references as complete proofs") in its purest
form. Root cause: the `nlinarith` certificate wrapped in `le_of_not_gt`
short-circuited decompilation (`exact_hit=True`). Post-fix: explicit chain,
`justification_complete=True`, `ROUND_TRIP_VERIFIED`.

## 3. REPRODUCED — broken field-certificate sequencing (pre-fix `elem_11_rat_div_cancel`)

Actual kernel output in the Mathlib workspace for the emitted step
`have h_final : ((a / b) * b) = a := by field_simp; ring`:

```
error: No goals to be solved
```

`field_simp` alone closes `(a/b)*b = a`; the `; ring` sequence then fails.
Post-fix (`field_simp <;> ring`): `ROUND_TRIP_VERIFIED`.

## 4. REPRODUCED — profile-mixing `sorryAx` artifact (pre-fix)

Under `lean-mathlib`, a `By theorem sq_nonneg` reference emitted
`exact Morph.sq_nonneg (a - b)` — a name that does not exist in the Mathlib
workspace. Actual kernel output:

```
error(lean.unknownIdentifier): Unknown identifier `Morph.sq_nonneg`
'MorphGenerated.am_gm_rt' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

The forbidden-axiom audit detected `sorryAx` and the pipeline reported `OPEN`
(the trust model held — no fabricated success), but the artifact was broken.
Post-fix: live-environment resolution or honest `UNKNOWN_THEOREM`; the
`Morph.*` name can no longer be emitted into a Mathlib target (test_07).

## 5. REGRESSION-TESTED — corrupted justification (test_06)

The explicit chain with a corrupted premise (`0 <= (a - b) ^ 3` instead of
`^ 2`) is **never `PROVED`**: the `exact sq_nonneg (a - b)` term no longer
matches the goal, Lean reports an error, the audit forbids any `sorryAx`
recovery from counting as success, and ERROR diagnostics surface. Statement
drift cannot pass silently (cf. Round 4 Arm G: 4/8 silent slips caught).

## 6. REGRESSION-TESTED — non-matching SOS goal (test_03)

`0 ≤ x² + y² + z²` proved by `nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]`
decompiles **without** any `c_sos_*` step (the structural gate rejects the
goal), with an honest derivation note and a recorded unresolved obligation. The
pre-fix substring heuristic would have fabricated `0 ≤ (x−y)²` + expansion
claims for this goal.

## 7. REGRESSION-TESTED — no vacuous QED invariant (test_04)

For every generated discourse in the Round 6 suite: `justification_complete`
⟺ (step lines emitted ∧ no notes); incomplete discourse always carries both the
`# [MORPH] derivation note` line and the
`DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` ledger obligation.

## 8. REGRESSION-TESTED — honest failure on unavailable names (test_07)

`am_gm_two` (a MORPH-local name with no Mathlib counterpart) resolves to `None`
under `lean-mathlib` — an honest `UNKNOWN_THEOREM`, never a fabricated or
stale Mathlib name. The `lean-core` registry is unchanged
(`sq_nonneg → Morph.sq_nonneg`).

## 9. Carried forward (unchanged, still passing)

- Round 3 forward mutation suite: 12/12 detected.
- Round 5 reverse mutation suite: 19/19 detected (all 89 baseline tests pass
  after the Round 6 changes — no mutation-detection regression).
- Round 4 Arm G ablation result (uncertified compilation allowed 4/8 silent
  statement slips) remains the standing evidence that certification is
  load-bearing.

## 10. Limitations of the Round 6 adversarial set (honest disclosure)

- J3's counterexample targets the *reconstruction-fabrication* failure mode; it
  does not (and cannot) show the structural gate is complete for all inequality
  families — only that the AM-GM fragment boundary is real.
- The wrapper-suppression set is deliberately small and conservative
  (4 observed heads); an unseen wrapper head with family evidence degrades to
  the pre-Round-6 behavior (honest `OPEN`, never silent success) rather than
  mis-reconstructing.
- No human-subject comprehension claims are made (OB-R5-05 remains open).