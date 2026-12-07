# MORPH Round 6 — Verification Record

**Epistemic Status**: `VERIFICATION RECEIPT` — every result below was produced by
an actual run on this machine during the Round 6 session (2026-12-07) with the
actual Lean 4.36.0 compiler and the prebuilt local Mathlib workspace. Raw logs
and JSON results are preserved in the repository.

---

## 1. Baseline (pre-change) verification

| Check | Result |
|---|---|
| Test suite (Round 1–5) | **80/80 OK** (110.5 s) |
| Lean metatheory build artifacts | 16 modules present; incremental build clean |
| OB-R5-02 reproduction | `elem_07_am_gm_2` / `elem_11_rat_div_cancel` both `EXPOSITION_SEMANTICALLY_CERTIFIED`, roundtrip `OPEN` — reproduced exactly |
| Profile-mixing defect | reproduced: `Morph.sq_nonneg` unknown in Mathlib workspace → declaration depended on `[propext, sorryAx, Classical.choice, Quot.sound]` → audit reported `FORBIDDEN_AXIOM` (trust model held) |
| `field_simp; ring` defect | reproduced in Mathlib workspace: `error: No goals to be solved` |

## 2. Post-change verification (M1 `f0ee844` + M2 `cee7cc2`)

### 2.1 Test suite
`python3 -m unittest discover -s tests -p 'test_*.py'` → **89/89 OK** (118.5 s):
80 baseline tests (zero regressions, including all Round 3/4/5 adversarial and
round-trip tests) + **9 new Round 6 tests**
(`tests/test_round6_justification_roundtrip.py`: test_00–test_08).

### 2.2 Lean metatheory build
`lake build Morphed` → **36 jobs, 0 errors, 0 warnings** (17 modules).
Axiom audit of the new module (actual kernel `#print axioms`):

| Declaration | Axioms |
|---|---|
| `Morph.Just.sos_chain_inference_preserving` (J1) | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Just.chain_premises_kernel_discharged` (J2) | `[propext, Classical.choice, Quot.sound]` |
| `Morph.Just.loose_fragment_not_inferential` (J3) | `[propext, Classical.choice, Quot.sound]` |

Forbidden-token audit: zero `sorry`/`admit`/`sorryAx`/custom axioms in source and
output (the only `sorry`/`admit` occurrences in the module are the prohibition
statement in its docstring).

### 2.3 True round-trip verification (actual Lean 4 kernel)
`benchmarks/round6_roundtrip_verification.py` (astop-registered job
`MORPH_R6_RTVERIFY`, exact PID pinned, terminal event `exited_successfully`
exit code 0, ACKed) → **10/10 `ROUND_TRIP_VERIFIED`** (Round 5: 8/10):

| Target | Profile | Status | Explicit justification |
|---|---|---|---|
| `elem_01_sq_sum` | lean-mathlib | ROUND_TRIP_VERIFIED | note (OB-R6-01, alternative derivation) |
| `elem_07_am_gm_2` | lean-mathlib | ROUND_TRIP_VERIFIED | **yes** — `By theorem sq_nonneg(a - b)` / `Have h_expand` / `Since` chain |
| `elem_11_rat_div_cancel` | lean-mathlib | ROUND_TRIP_VERIFIED | **yes** — `Since hb, h_field` |
| `elem_14_int_succ_lt` | lean-mathlib | ROUND_TRIP_VERIFIED | note (OB-R6-01, alternative derivation) |
| `elem_17_int_trans` | lean-mathlib | ROUND_TRIP_VERIFIED | yes — `Since h1, h2` |
| `elem_27_pythag_345` | lean-mathlib | ROUND_TRIP_VERIFIED | yes — `Certify` |
| `struct_01_lemma_a` | lean-core | ROUND_TRIP_VERIFIED | yes |
| `struct_03_chain_3` | lean-core | ROUND_TRIP_VERIFIED | yes |
| `struct_08_eq_chain` | lean-core | ROUND_TRIP_VERIFIED | yes |
| `struct_18_comp_cert_large` | lean-core | ROUND_TRIP_VERIFIED | yes |

Raw per-target results (De Bruijn hashes, elapsed times, obligations):
`benchmarks/round6_roundtrip_results.json`.

### 2.4 Local-model pilot (mission §8)
`benchmarks/round6_local_model_pilot.py` (astop-registered job `MORPH_R6_PILOT`,
PID 29964, exit code 0, ACKed; 335.5 s wall) — full measured results in
`docs/ROUND6_LOCAL_MODEL_EXPERIMENT.md`; raw results
`benchmarks/round6_local_model_pilot_results.json`; 52 raw model/Lean artifacts
in `benchmarks/round6_pilot_artifacts/`. Headline numbers: A 5/10, B 6/10
(100% certified), C 5/10 (100% certified), D 27/27 clean-axiom extractions,
**E 6/6 round-trip verified**.

## 3. Verification methodology notes

- **No fabricated verification**: every `PROVED`/`ROUND_TRIP_VERIFIED` claim in
  this document traces to a `lake env lean` run in the actual workspace
  (MORPH repo for `lean-core`, `/Users/ada/opt/finer/lean` for `lean-mathlib`)
  with a clean `#print axioms` audit.
- **Status lattice discipline**: the seven-way lattice
  (`KERNEL_VERIFIED` / `SEMANTICALLY_CERTIFIED` / `DERIVATION_CERTIFIED` /
  `ROUND_TRIP_VERIFIED` / `PARTIAL_EXPOSITION` / `OPEN` / `UNSUPPORTED`) was
  never collapsed; round-trip passes as *alternative derivations* (T01/T05,
  elem_01/elem_14) are reported together with their recorded derivation-fidelity
  obligations.
- **aSTOP supervision**: both long jobs were registered by exact PID with log
  tails, supervised by named exit waits, terminal events verified
  (`exit_code: 0`, `terminal_state: exited_successfully`) before ACK; pending
  events for other jobs/sessions were left untouched.
- **Integrity spot-checks during the session**: the corrupted-justification test
  (test_06) confirms a `^3` vs `^2` premise slip is never `PROVED`; the
  non-matching SOS goal (test_03) confirms no fabricated chain; the registry
  separation test (test_07) confirms `Morph.*` names can no longer be emitted
  into a Mathlib target and unavailable names fail honestly.

## 4. Reproduction

```bash
# Full test suite (89 tests)
python3 -m unittest discover -s tests -p 'test_*.py'

# Lean metatheory (17 modules, 36 jobs) + axiom audit
lake build Morphed
printf 'import MorphJustification\n#print axioms Morph.Just.sos_chain_inference_preserving\n' | lake env lean --stdin

# True round-trip verification (10 targets)
python3 benchmarks/round6_roundtrip_verification.py

# Local-model pilot (requires Ollama with qwen4:35b-a3b-nvfp4)
python3 benchmarks/round6_local_model_pilot.py
```