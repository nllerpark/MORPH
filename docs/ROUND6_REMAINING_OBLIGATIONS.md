# MORPH Round 6 — Remaining Obligations

**Epistemic Status**: `OPEN OBLIGATION` ledger — updated after the Round 6
verification runs. IDs are stable; discharged obligations are struck through
with their discharge evidence, and Round 6 additions are numbered OB-R6-*.

---

## Discharged in Round 6

- ~~**OB-R5-02 — Round-trip coverage on nonlinear/field certificates**~~ —
  **DISCHARGED.** `elem_07_am_gm_2` and `elem_11_rat_div_cancel` now reach
  `ROUND_TRIP_VERIFIED` against the actual Lean 4 kernel with *explicit*
  justification chains (`By theorem sq_nonneg(a - b)` / `Have h_expand` /
  `Since …`; `Since hb, h_field`). All 10/10 Round 5 round-trip targets verify
  (`benchmarks/round6_roundtrip_results.json`). Mechanized support:
  `MorphJustification.lean` J1/J2; tests `test_round6_justification_roundtrip.py`
  test_00–test_05.

## Partially addressed in Round 6 (not discharged)

- **OB-R5-04 — Deep tactic-term inversion**: the wrapper-suppression rule closes
  the two *observed* certificate-wrapper failure modes (SOS/AM-GM and field
  cancellation families). `aesop`/`simp`/`grind` traces beyond `value_depth=16`
  remain honestly classified (`CERTIFIED_ALTERNATIVE_DERIVATION`,
  `VERIFIED_THEOREM_REFERENCE`, `PARTIAL_EXPLANATION`) and never mis-represented.
  **Remains open** for deep/strategic tactic traces.
- **OB-R5-01 — Metric & custom Mathlib constant decoding**: unchanged
  (9/102 benchmark declarations remain `PARTIAL_EXPOSITION` opaque terms;
  `Dist.dist`, `id`, custom metatheory inductives). Round 6 did not extend
  `D_Lean` notation coverage.

## Carried forward unchanged (verified still open in Round 6)

| ID | Obligation | Round 6 status |
|----|-----------|----------------|
| OB-R3-1 / OB-R4-01 | Mechanized source-parser verification (surface lexing in Python TCB) | **Open** — unchanged |
| OB-R3-2 / OB-R4-02 | `MorphCertValidator` beyond the scalar/FOL fragment (abstract Mathlib spaces) | **Open** — unchanged |
| OB-R3-3 | `Subspace` implicit-instance `stmt_iff` support (R2) | **Open** — unchanged |
| OB-R4-03 | General multi-premise Lambek cut-elimination & free prose | **Open** — unchanged |
| OB-R4-04 | Global minimum-register DAG pebbling (NP-hard; greedy admissibility-preserving scheduler) | **Open** — unchanged |
| OB-R4-05 | Hybrid compact spec with 1–2 micro-examples | **Open** — unchanged |
| OB-R4-07 | Intrinsic mathematical discovery (`mathCost` conservation) | **Open** — unchanged (by design) |
| OB-R5-03 | General dependent type families in `D_Lean` | **Open** — unchanged |
| OB-R5-05 | Empirical human-mathematician comprehension study | **Open** — unchanged |
| OB-R5-06 | General logical-equivalence undecidability in `morph sync` (conservative `UNKNOWN`) | **Open** — unchanged |
| OB-R3-1 (analysis) | Higher-analysis coverage (ε–δ multi-step, Lebesgue/DCT, orthonormal eigenbases) | **Open** — unchanged |
| OB-R3-2 (TeX) | TeX frontend parity for research-math notation (⟨x,y⟩, ‖x‖, limits) | **Open** — unchanged |

## New Round 6 obligations

- **OB-R6-01 — Tactic-certificate families without discourse syntax.**
  The ring-normalization family (`ring`) and the hypothesis-free linear-arithmetic
  family (`omega`) reconstruct honestly but have **no controlled-discourse step
  syntax** yet: `elem_01_sq_sum` and `elem_14_int_succ_lt` pass their round-trips
  as kernel-checked *alternative derivations* with
  `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` recorded. Closing this requires a
  mathematical-notation step marker (e.g. an explicit "normal-form expansion"
  step) that does **not** transfer Lean tactic complexity into the source DSL.
  Mitigation in place: honest notes + ledger obligations; never a vacuous QED.

- **OB-R6-02 — Case-split branch structure in controlled discourse.**
  Decompiled `Classical.byCases`/case-split branches are disclosed via derivation
  notes but are not yet emitted as `Consider two cases: … / Case 1 … / Case 2 …`
  structures (the forward grammar already accepts them). Round 6 chose disclosure
  over speculative generation; emitting branch structure from decompiled branches
  is the concrete follow-up.

- **OB-R6-03 — Live-resolution import-candidate coverage.**
  `lean-mathlib` live resolution tries a small domain-mapped candidate import set
  (`ordered_field`, `int`, `matrix`, `sum`). A genuine Mathlib name reachable only
  through an import outside that set now fails honestly (`UNKNOWN_THEOREM`) —
  correct, but coverage is narrow. Extending candidates must keep the
  never-fabricate guarantee.

- **OB-R6-04 — Lattice-shift disclosure in Round 5 comparison runs.**
  Round 6's honesty fixes change reported statuses for declarations that previously
  ended in bare-`Therefore` discourses: they now additionally record
  `unresolved_obligations` (and can surface as `PARTIAL_EXPOSITION` at
  `level="statement"` where no round-trip is attempted). Any future comparison
  against Round 5 benchmark JSON must account for this intentional, disclosed
  shift; the Round 5 raw results are preserved unmodified.

## Explicit non-goals (mission §3/§7 discipline)

- No new abstract metatheorems were added beyond J1–J3, each of which mechanizes
  a property the shipped compiler now depends on.
- Statistical/PRISM sufficiency scores are never presented as logical validity
  (`Morph.Information.sufficiency_not_logical_validity` remains the governing
  result).
- The local-model self-hosting question (mission §8) is addressed by a *pilot*;
  scale-up decisions are deferred to its measured results
  (`ROUND6_LOCAL_MODEL_EXPERIMENT.md`).