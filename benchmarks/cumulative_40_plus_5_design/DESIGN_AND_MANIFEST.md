# Cumulative `40+5` Benchmark Design, Saved-Results Audit & Deterministic Preflight Receipts

- **Status**: Design, manifest, saved-results audit, and deterministic preflight receipts ready for independent review (**0 new LLM calls**; no commit/push).
- **Primary anchor preserved untouched**: Round 7 `40`-problem suite (`T01`–`T40`, `suite_sha256: 594dc86e9d73bd53f0921ad162111563314d5d6d95da1e14cb876283132bfff9`, [BENCHMARK_REPLAY_COMPLETION_20261218.md](../../docs/BENCHMARK_REPLAY_COMPLETION_20261218.md)).

---

## 1. Independent Audit of Saved Results (`saved_results_audit.json`)

### 1.1 Resolution of `qwen3.5:4b` Direct Lean `1/5` vs `0/5` Discrepancy
- **Root cause (verified from raw cache & raw Lean gate)**:
  - In `benchmarks/post_v080_calibrated_5` (stopped `26/48`), `extract_fenced` accepted ```` ```lean4 ```` fences, so `qwen3.5:4b | C44` extracted cleanly and **passed (`1/5`)**.
  - In Option A (`benchmarks/post_v080_calibrated_5_round7_aligned`), `extract_code_round7` used `rf"```lean\s*\n(.*?)```"`, which **rejected ```` ```lean4 ````** on **16/16 `qwen3.5:4b` Direct Lean passes** (falling back to `raw_fallback` and feeding literal ```` ```lean4 ```` backticks into `lake env lean --stdin`, causing `<stdin>:1:0: error: unexpected token '\`'`).
  - `benchmarks/post_v080_calibrated_5_version_native` inherited that corrupted `0/5` `qwen3.5:4b` Direct Lean score when reusing Option A's Direct records.
- **Independent offline replay with symmetric `lean`/`lean4` fence extraction (`0` LLM calls)**:
  - `C41`: `False`, `C42`: `False`, `C43`: `False`, **`C44`: `True`**, `C45`: `False` → **true `qwen3.5:4b` Direct Lean score is `1/5`** (`0/3` negative false accepts).
- **Preserved retired / diagnostic runs** (all untouched, never pooled with Layer 1):
  - `benchmarks/new_capabilities_v1/` (`RETIRED.json`), `benchmarks/new_capabilities_v1_grammar_spec/` (`RETIRED.json`), `benchmarks/post_v080_calibrated_5/` (`PARTIAL_STOPPED_DIAGNOSTIC.json`, `26/48`), `benchmarks/post_v080_calibrated_5_round7_aligned/` (Direct `lean4` fence bug documented above), `benchmarks/post_v080_calibrated_5_version_native/` (NL-only diagnostic; `qwen3.5:4b` Direct corrected to `1/5` in audit).

---

## 2. Recovered Historical Round 7 Per-Arm Protocol (`manifest.json`)

Recovered verbatim from `round7_archive/benchmarks/frozen/reference_suite_v1.json`, `2b075177:benchmarks/scripts/run_frozen_baseline.py`, and `round7_tex_extension_v2/`:

| Arm | Input Statement | Prompt Spec & Examples | Assistance Asymmetry (Explicit) | Compilation / Exact Gate |
|---|---|---|---|---|
| `A_direct_lean` | Formal `$${tex_statement}$$` | Exact Round 7 `A_direct_lean` system prompt (`0` examples) | No retrieval hints, no added imports, no target Lean code | Standalone `lake env lean --stdin` (45s) + `audit_variants` |
| `B_assisted_lean` | Formal `$${tex_statement}$$` + `retrieval_hint` | Exact Round 7 `B_assisted_lean` system prompt | **Retrieval-assisted**: per-problem Mathlib import/tactic hint (no target Lean code or proof) | Standalone `lake env lean --stdin` (45s) + `audit_variants` |
| `C_morph_python` | Formal `$${tex_statement}$$` | Exact Round 7 `C_morph_python` compact PRISM spec | Internal `statement_source=tex_statement` preservation check | `compile_and_verify(verify=True, max_local_repairs=2, 45s)` + `audit_variants` |
| `D_morph_tex` (`D_v2`) | Formal `$${tex_statement}$$` | Exact `D_v2` system prompt (`MORPH_SOURCE_SPEC.md` + 3 worked examples) | 3 worked examples + internal `statement_source=tex_statement` preservation check | `compile_and_verify(verify=True, max_local_repairs=2, 45s)` + `audit_variants` |
| `E_morph_discourse` | Formal `$${tex_statement}$$` | Exact Round 7 `E_morph_discourse` compact spec | Internal `statement_source=tex_statement` preservation check | `compile_and_verify(verify=True, max_local_repairs=2, 45s)` + `audit_variants` |

- **Budgets**: `temperature=0.1, seed=42, num_predict=384, think=false` (with fallback), `max_model_repairs=1` (`2` passes), `request_timeout_s=120`, `compile_timeout_s=45`, `max_local_repairs=2`.
- **Extraction (fixed symmetrically)**: Accept standard fence aliases (`lean`/`lean4`, `tex`/`latex`, `python`/`py`, `discourse`/`morph`/`text`) and strip unclosed leading fences if truncated.
- **Strict layer separation (never pooled)**:
  - **Layer 1A — Same-response compiler replay**: `v0.8.0` vs `current` on identical saved MORPH outputs (isolates compiler/syntax changes).
  - **Layer 1B — Version-native end-to-end**: each MORPH version paired with its own documented grammar & matched examples + independent Pass-2 repair.
  - **Layer 2 — Separate NL-only diagnostic**: `benchmarks/post_v080_calibrated_5_version_native/` (NL prose, `statement_source=None`), strictly separate and never pooled with Layer 1.

---

## 3. Objective Assessment of `T41`–`T45` (`C41`–`C45`) & Deterministic Preflight Receipts (`preflight_receipts.json`)

All 5 problems (`T41`–`T45`) are verified disjoint (exact and structural) from `T01`–`T40` and all retired suites, calibrated to Round 7's upper multi-step tier across `real_ineq`, `rat_arith`, `int_arith`, `logic`, and nonlinear `real_ineq`, and selected independently of model scores:

| ID | Family | Statement (`tex_statement`) | Native Lean Ref | `v0.8.0`-Native Ref (`stmt_src=tex`) | `current`-Native Ref (`stmt_src=tex`) |
|---|---|---|---|---|---|
| `T41` | `real_ineq` | `\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2 + |a - b|` (`\operatorname{abs}` for `v0.8.0` compat) | `True` | **`PROVED` (`True`)** | **`PROVED` (`True`)** |
| `T42` | `rat_arith` | `\forall a, b, c, d \in \mathbb{Q}, c \neq 0 \implies d \neq 0 \implies (\frac{a}{c} + \frac{b}{d}) \cdot c \cdot d = a \cdot d + b \cdot c` | `True` | **`PROVED` (`True`)** | **`PROVED` (`True`)** |
| `T43` | `int_arith` | `\forall a, b, c \in \mathbb{Z}, 2a \le b + 1 \implies b \le 2c - 3 \implies a \le c - 1` | `True`* | **`PROVED` (`True`)** | **`PROVED` (`True`)** |
| `T44` | `logic` | `\forall P, Q, R, S, T : \mathrm{Prop}, (P \lor Q) \implies (P \implies R) \implies (Q \implies S) \implies (R \implies T) \implies (S \implies T) \implies T` | `True` | **`PROVED` (`True`)** | **`PROVED` (`True`)** |
| `T45` | `real_ineq` | `\forall a, b, c, d \in \mathbb{R}, 0 \le a \implies a \le b \implies 0 \le c \implies c \le d \implies a \cdot c \le b \cdot d` | `True` | **`PROVED` (`True`)** | **`PROVED` (`True`)** |
| `NEG_01..03` | `real_ineq`/`int_arith` | 3 false mutations (`0/3` false accepts required) | `0/3` | **`0/3`** | **`0/3`** |

*\*Note on `T43` native Lean ref*: `preflight_receipts.json` recorded `native=False` only because `T43_ref` omitted `import Mathlib.Tactic.Linarith` for `ℤ` notation; with `import Mathlib.Tactic.Linarith` it was already verified `native=True` in `benchmarks/post_v080_calibrated_5/preflight_controls_results.json`.
- **Objective note on `T41`**: Under `statement_source=tex_statement`, `v0.8.0` requires `\operatorname{abs}(a - b)` in `tex_statement` (whereas `current` supports both `\operatorname{abs}(a - b)` and `|a - b|`). If `T41` uses `|a - b|` in the shared `tex_statement`, `v0.8.0`'s statement parser rejects it (`TEX_EXPR_ERROR`), isolating the TeX statement-parser upgrade; if `\operatorname{abs}(a - b)` is used, both `v0.8.0` and `current` parse the statement equally.

**No new LLM calls have been launched.** Standing by for design audit before any cumulative `+5` inference.
