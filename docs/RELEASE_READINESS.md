# MORPH Release Readiness Report — Consolidated `v0.7.0` Candidate

**Milestone**: `v0.7.0` (Round 8 consolidation; Rounds 1–8)
**Author**: Park Junhu
**Report date**: 2026-12-09 (Asia/Seoul)
**Publication status**: **UNPUBLISHED** — the consolidated release remains local until the author explicitly authorizes publication. The public repository stays at the erratum commit `f9b580a`.

> MORPH: Toward an LLVM for Mathematics.
> Compiling Mathematics Instead of Training Models.
> Developed with Local LLMs. Empowering Small LLMs. Verified by Lean.

---

## 1. Exact Commits

| Lineage | Commit | Content |
|---|---|---|
| Public `main` | `f9b580a` | Benchmark reporting erratum (cherry-picked; published) |
| Local `main` | `3092b44` | Full Round 8 consolidation lineage (see §1.1) |
| Frozen compiler baseline | `1527c98` | Frozen small-model benchmark compiler commit |
| Frozen full baseline run | `869ec68` | 480/480 cells (40 problems × 3 models × 4 arms) |

### 1.1 Local lineage since the public erratum

| Commit | Milestone |
|---|---|
| `f1a7be3` | Round 8 M1 — arithmetic certificate reconstruction (OB-R6-01 discharged) |
| `d86605d` | Round 8 M2 — structured case analysis & induction (OB-R6-02 discharged) |
| `e7d5fb3` | Round 8 M3 — certified exact 2×2 matrix fragment (OB-R4-02 advanced) |
| `b1321a8` | Round 8 M4 — environment-backed Mathlib semantic linker (OB-R6-03 discharged) |
| `8036ec8` | Benchmark reporting erratum (local original; content-identical to public `f9b580a`) |
| `d3f024e` | Publication record for the erratum |
| `8b9a1a3` | Author metadata correction (canonical bibliographic naming Junhu, Park) |
| `ed0795a` | M5a — TeX proof-environment frontend with scope-preserving discourse lowering |
| `8b5f597` | Test-infrastructure fix (translator test collection) |
| `502ccea` | Round 8 documentation consolidation |
| `8868cdc` | §7 public deterministic CI verification infrastructure |
| `3092b44` | Post-milestone benchmark harness (frozen-protocol longitudinal rerun runner) |

### 1.2 History divergence (requires author decision)

Public `main` carries the cherry-picked erratum `f9b580a`; local `main` carries the
erratum original `8036ec8` plus all subsequent commits. The two erratum commits are
content-identical but have different SHAs, so local `main` is **not** a fast-forward
of public `main`. Publishing the consolidated release therefore requires either a
merge of public `main` into local `main` (recommended; preserves both histories,
normal push) or an author-directed history rewrite. **No force-push will be performed
without explicit authorization.**

---

## 2. Fresh Verification Evidence (this report's tree)

All figures below were recomputed for this report, not carried over from earlier rounds.

| Gate | Command | Result |
|---|---|---|
| Lean metatheory build | `lake build Morphed` (pinned `lean-toolchain` = `leanprover/lean4:v4.36.0`) | **PASS** — 19 modules, 40 jobs, 0 errors, 0 warnings |
| Per-declaration transitive axiom audit | `python3 benchmarks/scripts/audit_axioms.py` | **PASS** — 142/142 declarations; axioms ⊆ {propext, Quot.sound, Classical.choice}; no sorryAx; no forbidden constructs |
| Full regression suite | `python3 -m unittest discover -s tests -p 'test_*.py'` | **PASS** — 243/243 OK (164.8 s) |
| Clean-checkout simulation | full suite in a copy without any Mathlib workspace | **PASS** — 243 collected, 0 failed, 31 skipped (Mathlib-dependent tests self-skip honestly) |
| Benchmark report consistency | `python3 benchmarks/scripts/report_benchmarks.py --check` | **PASS** — all schema checks + 42/42 historical-document drift claims |
| Deterministic demos | forward (Python), discourse, M5a TeX proof, reverse decompile, round trip | **PASS** — 3× PROVED (statement preserved), 1× EXPOSITION_SEMANTICALLY_CERTIFIED, 1× ROUND_TRIP_VERIFIED |

### 2.1 Axiom profiles (fresh, 142 declarations)

| Transitive axioms | Count |
|---|---|
| {Classical.choice, Quot.sound, propext} | 59 |
| (none) | 38 |
| {propext} | 26 |
| {Quot.sound, propext} | 19 |

Per-declaration table: `docs/AXIOM_AUDIT.md`; machine-readable: `benchmarks/results/axiom_audit_latest.json`.

### 2.2 Recomputed counts

| Quantity | Value | Method |
|---|---|---|
| Lean metatheory modules | 19 | `ls src/lean/*.lean` |
| Lake build jobs | 40 | `lake build Morphed` |
| Formal top-level declarations | 338 | machine count (theorem/lemma/def/instance/structure/class/abbrev/opaque/inductive) |
| Theorem/lemma declarations | 142 | machine count (audited individually above) |
| Substantive metatheorems | ≈90 | documented classification (approximate; see `docs/THEOREM_INVENTORY.md`) |
| Flagship mathematical result clusters | ≈28 | documented classification (approximate; see README §4) |
| Formalized negative results / counterexamples | 8 | machine count of the named negative-result declarations |
| Regression test files | 17 | `ls tests/test_*.py` |
| Collected / passing regression tests | 243 / 243 | fresh suite run |

---

## 3. Mathematical Contributions (consolidated inventory)

Full inventory: README §3–§4, `docs/THEOREM_INVENTORY.md`, `docs/MATHEMATICAL_FOUNDATIONS.md`,
`PROOF_LEDGER.md`. Result families (12): representation-boundary integrity; certified
translation validation; scoped proof scheduling calculus; Lambek–Montague–DRT mathematical
language architecture; information-theoretic foundations of mathematical exposition; proof
representation complexity and complexity transfer; certified bidirectional compilation;
justification-preserving round-trip theory; arithmetic certificate reconstruction (J1–J5);
exposition compression theory; independently certified non-scalar matrix semantics (exact 2×2
fragment); M5a TeX proof-environment frontend (scope-preserving discourse lowering).

Formalized negative results (8): grammaticality does not imply provability; information
sufficiency does not imply logical validity; statistical sufficiency is not proof validity;
loose fragments are not inferential; MDL overhead counterexample; shortest is not clearest;
forward non-injectivity implies information loss; unsupported expressions are never
approximated.

---

## 4. Experimental Results

### 4.1 Frozen Round 7 baseline (preserved exactly)

- Location: `benchmarks/results/round07/baseline/runs/baseline_full` (480/480 cells; compiler `1527c98`; run at `869ec68`).
- Models: `llama3.1:8b`, `qwen3.5:9b`, `qwen3.5:4b` (permanent reference suite).
- Arms: A direct Lean, B assisted Lean, C MORPH Python, E MORPH discourse (D/F pending).
- Unmodified by Round 8 work; manifest header resolution recorded in the round07 manifest.

### 4.2 Post-milestone longitudinal rerun (Round 8 compiler) — COMPLETED

- Harness: `benchmarks/scripts/run_post_milestone_baseline.py` (commit `3092b44`), reusing the
  frozen suite verbatim (suite digest `sha256:594dc86e…`, statements digest `sha256:bebf4a64…`,
  both verified against the round07 manifest at startup; the frozen round07 tree is untouched).
- Compiler under test: local HEAD `3092b44` (build/audit/suite evidence in §2).
- Run `post_milestone_full` (2026-12-09): **480/480 cells** (40 problems × 3 models × 4 arms),
  909 raw rows including repair attempts, wall 1974.5 s (frozen: 1711.9 s). Integrity gate
  **PASSED** (recomputed from raw rows): 0 api-error cells, 0 statement-check disagreements.
- Arms: A/B/C/E — identical frozen protocol (prompts, controls, repair budgets, kernel
  verification, independent axiom audit, independent statement-equivalence checker).
- Arms D/F: **not run**. The frozen suite defines no prompt template for D (activation requires
  an explicit protocol amendment by the author; the implementation blocker was resolved by M5a)
  and no definition for F. No placeholder numbers.
- Results (frozen → rerun kernel-verified per 40; generated §5 of `docs/SMALL_MODEL_RESULTS.md`,
  README auto-generated section, and `benchmarks/plots/round08_post_milestone_full_longitudinal.svg`):

| Model | A direct | B assisted | C Python | E discourse |
|---|---|---|---|---|
| llama3.1:8b | 1 → 1 | 5 → 5 | 7 → 7 | 9 → 9 |
| qwen3.5:9b | 12 → 10 | 20 → 20 | 12 → 8 | 20 → 21 |
| qwen3.5:4b | 1 → 1 | 0 → 0 | 6 → 6 | 3 → 3 |

- Reproducibility: `llama3.1:8b` and `qwen3.5:4b` reproduce **bit-identically in all four
  arms** (per-cell token counts unchanged), which bounds the compiler-side effect of the
  Round 1–8 changes at zero for those models on this suite. `qwen3.5:9b` exhibits inference
  backend nondeterminism despite fixed sampling controls: arm B keeps the identical 20/40
  success set (slight token drift), while arms A/C lose and arm E gains a few problems.
- Attribution: arm A involves no MORPH compilation, so its 12 → 10 change is model/backend
  nondeterminism only. Arms B/C/E changes confound model nondeterminism with the Round 1–8
  compiler changes; the bit-identical llama/4b cells are the control that isolates the
  compiler side where measurable.
- Paired exact McNemar tests (frozen vs rerun, n = 40 per cell): A b/c = 3/1, p = 0.625;
  B 0/0, p = 1; C 6/2, p = 0.289; E 2/3, p = 1. **No paired change is significant in
  either direction**; no superiority or degradation claim is made, including for the
  qwen3.5:9b C-arm −10 pp movement, which is reported as an unfavorable observation.
- Run-level tokens 409,430 → 409,060. Certified-statement counts per cell (frozen → rerun):
  llama C 7 → 7, E 9 → 9; qwen3.5:9b C 12 → 8, E 20 → 21; qwen3.5:4b C 6 → 6, E 3 → 3.
- All headline numbers exist only via `benchmarks/scripts/report_benchmarks.py`
  (regenerated; `--check` passes: 42/42 historical claims plus round08 protocol identity).
- Status: **complete and committed**; this is a longitudinal record on the frozen development
  suite, not a held-out evaluation.

### 4.3 Benchmark erratum (published)

- Invalid Wilson confidence intervals repaired at the reporting layer; raw observations and
  success counts unchanged; paired complementarity analysis added (B∩E = 8/40, union 32/40
  labeled as a post-hoc oracle union). Public: `f9b580a`.

---

## 5. Unresolved Obligations (honest status)

Open: OB-R6-04 (benchmark status-lattice comparability), OB-R4-01 (surface-lexing trust
boundary — M5a extends but does not close it), OB-R4-02 (non-matrix non-scalar semantics:
Hilbert/filters/measures), OB-R4-03 (multi-premise Lambek cut elimination, free prose),
OB-R4-04/05/07, OB-R5-01 (9/102 declarations PARTIAL_EXPOSITION), OB-R5-03, OB-R5-05,
OB-R5-06.

Discharged this consolidation: OB-R6-01 (M1), OB-R6-02 (M2), OB-R6-03 (M4); OB-R5-04
discharged via impossibility result. Details: `OPEN_OBLIGATIONS.md`.

---

## 6. Public CI Status

- `.github/workflows/lean-core-verification.yml` (push/PR to `main`): pinned toolchain build
  with warning/error enforcement, per-declaration axiom audit, full regression suite (no LLM
  server), benchmark report consistency, five deterministic demos.
- `.github/workflows/mathlib-profile.yml` (`workflow_dispatch` only, experimental): consumer
  workspace pinned to Mathlib `v4.35.0-rc2` (`065356127b1dc0016f66b7283ce0ce2c4055aa55`) +
  toolchain `v4.35.0-rc2`. **Not yet executed on GitHub**; the local equivalent configuration
  is verified.
- Badges in README §8 activate when the workflows first run on the default branch (i.e., upon
  publication of the consolidated release).

---

## 7. Release Mechanics (awaiting author authorization)

1. Author reviews this report.
2. Reconcile the local/public divergence (§1.2) — recommended: merge public `main` into local
   `main`, normal push, no force-push.
3. Integrate rerun results into the auto-generated benchmark reporting (§4.2) and rerun
   `report_benchmarks.py --check`.
4. Bump version metadata (`CITATION.cff`, CHANGELOG `v0.7.0` section) per the existing
   convention; tag `v0.7.0`; publish.

**Addendum (2026-12-09)**: The author reviewed this report and explicitly authorized
publication. Steps 2–4 were executed: public `main` (`f9b580a`) was merged into local
`main` (merge commit `2de252c`; normal push, no force-push, no history rewrite); the
rerun results were already integrated in §4.2 with `report_benchmarks.py --check`
green; version metadata was bumped to `v0.7.0` (`CITATION.cff`, CHANGELOG, README);
tag `v0.7.0` was created on the release HEAD and pushed together with `main`. This
report remains the historical readiness record for the release.

**Nothing in steps 2–4 has been executed. No tag exists for `v0.7.0`. No push beyond the
erratum `f9b580a` has occurred.**
