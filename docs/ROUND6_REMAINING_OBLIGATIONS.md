# MORPH Round 6 — Remaining Obligations

**Epistemic Status**: `OPEN OBLIGATION` ledger — updated after the Round 6
verification runs; OB-R6-01 discharged in Round 8 (M1). IDs are stable;
discharged obligations are struck through with their discharge evidence, and
Round 6 additions are numbered OB-R6-*.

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
| OB-R3-2 / OB-R4-02 | `MorphCertValidator` beyond the scalar/FOL fragment (abstract Mathlib spaces) | **Partially discharged (Round 8 M3)** — matrices instance closed by `src/lean/MorphMatrixCert.lean` (independent `Mx4` model, kernel-checked soundness, 22 tests); Hilbert spaces, filters, measures, abstract Mathlib spaces remain **Open** |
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

- ~~**OB-R6-01 — Tactic-certificate families without discourse syntax.**~~ —
  **DISCHARGED in Round 8 (M1).** The ring family now emits an explicit
  normal-form chain (`Have h_nf_lhs: L = N.` / `Have h_nf_rhs: R = N.` /
  `Since h_nf_lhs, h_nf_rhs, h_final: L = R.`) and the hypothesis-free omega
  family an explicit difference certificate (`Have h_diff: (R - L) = c.` /
  `Since h_diff, h_final: <goal>.`), both kernel-verified against the actual
  Lean 4 kernel (10/10 round-trip targets; `benchmarks/round8_roundtrip_results.json`).
  The step markers are mathematical notation (normal-form expansion / constant
  difference), not transferred tactic complexity. Mechanized support:
  `src/lean/MorphArithmetic.lean` J4/J5; engines in
  `src/morph/reverse/normal_form.py`; tests
  `tests/test_round8_certificate_reconstruction.py`. Reconstructed steps are
  labeled `CERTIFIED_ALTERNATIVE_DERIVATION` — never an exact recovery of
  `ring`/`omega` internals. Sound-but-incomplete boundaries (Nat binders,
  non-constant differences, resource caps) are documented in
  `docs/ROUND8_CERTIFICATE_RECONSTRUCTION.md` §9.

- ~~**OB-R6-02 — Case-split branch structure in controlled discourse.**~~ —
  **Discharged in Round 8 (M2).** Decompiled classical case splits now emit the
  explicit controlled structure `Consider two cases: <cond>.` / `Case 1 (h_pos): …`
  / `Case 2 (h_neg): …`; the condition is the machine-checked `case_condition`
  `PropExpr` (never prose scraped from a branch label), so the emitted discourse
  re-parses to the same condition and the DRT scope/discharge gates apply
  unchanged. Branch-internal traces are deliberately not rendered: branch
  conclusions are re-derived kernel-checkable obligations, backed by the existing
  `Morph.Metatheory.scoped_case_split_sound` and `scope_weakening`.
  Genuine `Nat.rec` induction decoding completes the obligation: the extracted
  motive is beta-instantiated at `0`, `k`, and `k + 1` by capture-avoiding named
  substitution (`src/morph/semantics/substitution.py`), the induction variable is
  resolved from the recursor target, and `By induction on <n>:` /
  `Base case: …` / `Inductive step (k, ih): …` discourse is emitted behind a
  motive-is-goal gate plus a motive-instance consistency gate. Unrecognizable
  recursor shapes yield honest `PARTIAL_EXPLANATION` disclosure — the fabricated
  placeholder branches of the Round 5–7 decoder are removed. Kernel-verified:
  `struct_04_case_sign`, `struct_06_ind_add_zero`, `struct_07_ind_zero_add`
  (all `ROUND_TRIP_VERIFIED`, fully justified, no unresolved obligations);
  `struct_05_nested_cases` (conjunction of cross-theorem subproofs) keeps the
  honest disclosure note. Mechanized support: 24 Round 8 M2 regression tests;
  report `docs/ROUND8_STRUCTURED_DISCOURSE.md`.

- **OB-R6-03 — Live-resolution import-candidate coverage.**
  ~~Open.~~ **DISCHARGED in Round 8 (M4).** A persistent, version-keyed theorem
  index over the live Mathlib environment (504,733 `.thmInfo` theorems; 37,769
  unsafe names skipped and honestly counted; 10,764 modules; build ~83 s once,
  load ~1.2 s, lookup ~0 ms, full-index search ~80 ms) now sits in front of the
  legacy per-import-set scan (`src/morph/passes/env_index.py`,
  `src/morph/passes/linker.py`). Exact-name verification elaborates under the
  indexed declaring module, so genuine theorems outside the legacy domains
  resolve: `abs_real_inner_le_norm` (module
  `Mathlib.Analysis.InnerProductSpace.Basic`) resolves end-to-end —
  Cauchy–Schwarz via `by_theorem` compiles to `PROVED`, all five trust stages,
  clean kernel axioms, exact-module import emitted; with
  `MORPH_NO_ENV_INDEX=1` the same source fails honestly (`UNKNOWN_THEOREM`),
  preserving the legacy behavior as the fallback. The never-fabricate guarantee
  is unchanged: every indexed row comes from the live `Lean.Environment`,
  invented names never resolve at any entry point, and `None` never means
  “goal false”. Schema v1→v2 after a conclusion-head peeling defect fix
  (applied `.app` spines yielded `relation="?"`/empty typeclasses);
  toolchain/commit/schema changes force fresh state via the version key.
  14 Round 8 M4 regression tests; measured costs:
  `benchmarks/results/round08/env_index_report.json`; report:
  `docs/ROUND8_MATHLIB_SEMANTIC_LINKER.md`. Residual limits (definitions and
  axioms not indexed; unsafe-name theorems legacy-only; bounded search
  enrichment; statement-level retrieval, never proof reconstruction) are
  documented there.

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