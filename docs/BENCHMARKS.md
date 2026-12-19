# MORPH Benchmarks, Ablations, and Empirical Results

This document consolidates MORPH's deterministic verification benchmarks,
internally frozen theory-sensitive paired benchmarks, historical reproductions,
and local LLM evaluations. Historical results below are retained from archived
JSON outputs with their original protocols and compiler snapshots. No private
research names, private filesystem paths, or raw private model responses are
exposed.

## Current Work: Original 40-Problem Continuity

Start with the [recovery record](BENCHMARK_RECOVERY_20261218.md),
[continuity audit](BENCHMARK_CONTINUITY_AUDIT.md), and
[continuity manifest](../benchmarks/continuity_repair/manifest.json). The original
Round 7 suite contains `40` problems, `480` historical cells and `908` saved
attempts. The earlier fixed-response replay against `v0.8.0` and frozen
candidate `66eb580e…` is complete. Historical Round 7 compiler `1527c98a`
outcomes remain separate because extraction and statement-auditing rules
also differ from the historical evaluator.

TeX D on the same `40` problems is complete (`120` cells, `180` saved attempts).
The offline compiler-only replay applying frozen candidate `aa684811…` to the
existing `634` saved MORPH responses (`C`/`E`/`D`, `0` new LLM calls) is now
**complete and independently audited** (`verify_completed_replay.py --phase full`
→ `ok: true`, `0` regressions; transient host-load timeout on
`qwen3.5:4b | D_morph_tex | T32 | T0` at `616/634` was quarantined outside
active cache and succeeded cleanly in `28.88s` under recovered load within the
unchanged `45s` budget); see
[BENCHMARK_REPLAY_COMPLETION_20261218.md](BENCHMARK_REPLAY_COMPLETION_20261218.md).
The sealed cumulative `+5` extension (`T41`–`T45` + `NEG_01`–`03` under the
recovered Round 7 formal-TeX-statement protocol) is also complete and
independently audited (`111/111` cells, `0/3` false accepts across all
models/arms, `1/276` compile timeout on degenerate truncated Lean 3 output in
`llama3.1:8b | T42 | A_direct_lean | pass1`) in
[../benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md](../benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md)
and
[../benchmarks/cumulative_40_plus_5_design/independent_plus5_result_audit.json](../benchmarks/cumulative_40_plus_5_design/independent_plus5_result_audit.json).
Existing extension fixtures are tracked separately in the local internal
feature-delta inventory (excluded from public release)
and do not enlarge the original-suite denominator. The v6 run was retired at
`60/228` records; the changed-protocol `fair_3way_round7_v1` was retired at
`53/240` cells. Both are excluded from longitudinal comparisons.

All result sections below are historical snapshots. Labels such as
`current_full`, `new`, or candidate in archived records identify the compiler
used for that experiment, not the latest working tree. The V4 tables describe a
separate target-supplied proof-generation protocol.

> [!IMPORTANT]
> **Provenance, Independence, and Statistical Disclosures**:
> - **No third-party public preregistration**: All benchmark specifications and
>   locks below were **internally frozen** (SHA-256 hashed locally prior to
>   execution), not publicly preregistered in an external registry.
> - **Development-informed vs. unestablished-independence suites**: Historical
>   Round 3 (`n=40`), Round 4 (`n=20`), and v0.7.0 longitudinal suites are
>   **development-informed**. The frozen 140-case general suite
>   (`morph-expanded-140-v1`) and its 14-case common-support slice
>   (`morph-expanded-140-v1-common-support-14`) are labeled
>   **`externally_sourced_unestablished_independence`**: statements were authored
>   from external textbook/course topic families with proof witnesses excluded
>   from prompts, but independence from LLM pretraining data is unestablished.
>   **Do not treat these as independent held-out LLM evaluations.**
> - **Pooled McNemar dependence**: Pooling across models (`n=42`: `14` problems
>   × `3` models) or models × arms (`n=84`) repeats the same `14` problems across
>   rows, violating McNemar's i.i.d. independence assumption. Pooled McNemar
>   `p`-values are therefore reported as **descriptive summaries only**; the
>   non-repeated paired tests are the per-model per-arm exact McNemar tests
>   (`n=14`).
> - **Common-support scores vs. unmeasured full-suite conservative lower bounds**:
>   In Section 4, only the `14` common-support cases were evaluated with local
>   LLMs. Dividing accepted counts by `140` (or `420`) yields **conservative
>   lower bounds** assuming `0` passes on the `126` unmeasured cases — **not**
>   observed full-suite pass rates (in particular, `direct_lean` and
>   `search_assisted_lean` were not run on the other `126` cases).
> - **Local-only evaluation subjects**: All model-assisted runs used locally
>   installed Ollama models on loopback (`127.0.0.1`) with full SHA-256 digest
>   verification and zero hosted API calls.

---

## 1. Separated Deterministic Verification Suite (`0` LLM Calls)

Measured deterministically against the then-recorded release candidate (`0` LLM calls; Lean
`v4.36.0` core + isolated local Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`,
Lean `v4.35.0`):

| Category | Passed / Total | Failures / Errors / Skipped | Wall Time |
|---|---:|---:|---:|
| Forward compilation & error recovery | `111 / 111` | `0 / 0 / 0` | `215.6s` |
| Semantic preservation, reverse & round-trip | `153 / 153` | `0 / 0 / 0` | `995.8s` |
| Adversarial certification & security | `89 / 89` | `0 / 0 / 0` | `565.1s` |
| **Total deterministic suite** | **`353 / 353`** | **`0 / 0 / 0`** | **`1776.5s`** |

Post-change targeted regressions additionally verified:
- `tests/test_reverse_dependent_nat_bridge.py`: `10 / 10` OK
- `tests/test_reverse_kernel_certificate.py`: `18 / 18` OK
- `tests/test_kernel_replay_integration.py` (pinned local Mathlib): `2 / 2` OK
  (`TensorProduct.add_tmul` and `Nat.card α = Fintype.card α` retain hazards
  when `roundtrip=False` and discharge cleanly via
  `KERNEL_RECONSTRUCTION_VERIFIED` when `roundtrip=True`; opaque
  `Nat.card (Fin n)` fails closed even under replay)
- Combined reverse/adversarial/benchmark policy batch: `143 / 143` OK (`98.1s`)

---

## 2. Internally Frozen Theory-Sensitive Paired Benchmark & Isolated Ablations

This archived comparison used the then-published commit (`2b07517`, pre-theory baseline), the full
recorded release candidate (`current_full`), and isolated feature ablations on identical
fixed inputs (**compiler/theory effects**, zero LLM variance).

### 2.1 Dependent Nat/Fin/Pi Serialized Wire (`MorphSerializedWire.lean`)

| Suite & Subset | `2b07517` Baseline | Candidate (v1) | Candidate (v2) | `ablation_no_serialized_wire_cert` | Notes |
|---|---:|---:|---:|---:|---|
| Internally frozen v1 valid (`n=6`) | `0 / 6` | `1 / 6` | **`4 / 6`** | `0 / 6` | Verified nonzero `OfNat.ofNat` + `HAdd.hAdd`/`Nat.add` metadata raises valid certification `1/6 → 4/6`. The remaining `2/6` fail closed honestly because Lean 4 abstracts compound `Nat.succ_pos` proofs into `._proof_1` auxiliary constants. |
| Internally frozen v1 negative (`n=6`) | `0 / 6` (no checker) | **`6 / 6` rejected** | **`6 / 6` rejected** | `0 / 6` (disabled) | `0` false acceptances across unbound local, mismatched positivity witness, wrong universe, duplicate JSON key, unknown extra field, forged index. |
| Separately frozen v2 valid (`n=4`) | `0 / 4` | — | **`4 / 4`** | `0 / 4` | `HAdd`, beta-applied `OfNat`, `Nat.succ`/`Nat.add`, and `Fin.mk` definitions certified end-to-end. |
| Separately frozen v2 negative (`n=3`) | `0 / 3` | — | **`3 / 3` rejected** | — | Mismatched `OfNat` dictionary (`9` vs `4`), wrong `HAdd` universe (`u_1`), wrong `Add` instance (`instAddInt`) rejected in both Python and Lean. |

### 2.2 Algebraic/Typeclass Decoding & Exposition Compression

- **`TensorProduct` decoding**: `(m₁ + m₂) ⊗ₜ[R] n = m₁ ⊗ₜ[R] n + m₂ ⊗ₜ[R] n`
  moved from `fully_decoded=False` (`1` opaque term) in `2b07517` to
  `fully_decoded=True` (`0` opaque terms) in `current_full`, while retaining
  `TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT` fail-closed until discharged by
  exact kernel replay (`KERNEL_RECONSTRUCTION_VERIFIED`, replay not synthesis).
- **Exposition compression**: across `8` multi-step derivations,
  `enable_compression=True` reduced step count from `29` (`ablation_no_compression`)
  to `10` (`-65.5%`) while preserving scope.
- **Forbidden-axiom negative controls**: `sorryAx` and custom axioms are
  rejected from proof certification (`clean_axioms=False`,
  `derivation_certified=False`, `roundtrip_verified=False`).

### 2.3 Bounded DAG Sharing Scaling (`depths d = 4..24`) — Baseline Reconciliation

Three distinct regimes are explicitly separated so there is no ambiguity between
`0/5`, `3/5`, and `5/5`:
- **`2b07517` baseline (`0 / 5`)**: lacked `kernel_certificate.py` and `proofDag`
  extraction completely.
- **Candidate v1 (`3 / 5`)**: under the initial default `value_depth=16`,
  `d = 4, 8, 12` passed kernel verification while `d = 16, 20` failed closed
  with `depth_limit`.
- **Candidate v2 (`5 / 5` on v1 depths `d = 4..20`, plus `d = 24` in v2)**:
  with configurable bounded `value_depth=64, max_dag_nodes=10_000`:

| Depth / Budget Control | `dag_nodes` | `tree_expansion` | `current_full` (DAG shared) | `ablation_no_dag_sharing` (tree-unrolled) | Byte Delta |
|---|---:|---:|---|---|---:|
| `d = 4` | `18` | `78` | `908` B (`ok=True`) | `985` B (`ok=True`) | `-7.8%` |
| `d = 8` | `22` | `130` | `1,461` B (`ok=True`) | `1,681` B (`ok=True`) | `-13.1%` |
| `d = 12` | `26` | `182` | `2,021` B (`ok=True`) | `2,385` B (`ok=True`) | `-15.3%` |
| `d = 16` | `30` | `234` | `2,581` B (`ok=True`) | `3,093` B (`ok=True`) | `-16.6%` |
| `d = 20` | `34` | `286` | `3,141` B (`ok=True`) | `3,801` B (`ok=True`) | `-17.4%` |
| `d = 24` (separately frozen v2) | `38` | `338` | `3,701` B (`ok=True`) | `4,509` B (`ok=True`) | `-17.9%` |
| Tight `max_dag_nodes=8` | `13` | — | Fail-closed (`node_limit`) | Fail-closed | Safe budget cap |
| Tight `max_emitted_bytes=100` | `26` | — | Fail-closed (`byte budget`) | Fail-closed | Safe budget cap |

### 2.4 Cached Identical LLM Output Replay (Compiler-Only Effect Isolation)

Replaying `33` identical cached pilot MORPH-arm LLM responses (`0` new LLM
inference, `0` prompt change) against `2b07517` vs. `current_full`:
- **Environment confounder disclosed**: `2b07517` did not support
  `MORPH_MATHLIB_DIR` in `env_config.py`, so `lean-mathlib` verification deltas
  reflect isolated-workspace resolution rather than parser changes.
- **Unconfounded parse deltas**: `morph_tex` gained `+1` parsed (`1/12 → 2/12`)
  from generic `_expand_numeric_products`; `morph_discourse` (`4/9 → 4/9`) and
  `morph_python` (`2/12 → 2/12`) showed `0` static-replay parse delta. Diagnosis
  confirmed static failures were predominantly off-grammar model outputs
  (`7/12` `PYTHON_SYNTAX_ERROR` in Python; `7/12` free-form prose
  `UNRECOGNIZED_DISCOURSE` in TeX), properly rejected fail-closed.

---

## 3. Historical Reproduction (Development-Informed, Exact Digests, Zero Regression)

Reproduced historical Round 3 Python (`n=40`) and Round 4 Discourse (`n=20`) on
pre-curation baseline vs. the recorded candidate with exact historical model digests,
identical cases, matched budgets, and independent `Lean.Meta.isDefEq` +
`ALLOWED_AXIOMS` auditing (`exact-v2`):

| Suite & Arm | Model & Verified Digest | Baseline (`first / final` exact) | Candidate (`first / final` exact) | Delta |
|---|---|---:|---:|---|
| Round 3 Python (`n=40`) | `llama3.1:8b` (`46e0c10c...`, `Q4_K_M`) | `11 / 14` | `11 / 14` | `0` (identical) |
| Round 3 Python (`n=40`) | `qwen3.5:9b` (`6488c96f...`, historical GGUF `Q4_K_M`) | `19 / 29` | `19 / 29` | `0` (identical) |
| Round 4 Discourse (`n=20`) | `llama3.1:8b` (`46e0c10c...`, `Q4_K_M`) | `3 / 4` | `3 / 4` | `0` (identical) |
| Round 4 Discourse (`n=20`) | `qwen3.5:9b` (`6488c96f...`, historical GGUF `Q4_K_M`) | `5 / 14` | `5 / 14` | `0` (identical) |

*(Preserved public v0.7.0 longitudinal baseline on the 40-case development suite:
`480/480` cells across 4 arms × 3 models showed no significant paired drift
between frozen baseline and post-milestone rerun; exact McNemar `p ≥ 0.289`.)*

That completed `480/480` report is an archived v0.7.0 result. It is not a
completion report for the current `908`-attempt saved-response replay; the
[continuity audit](BENCHMARK_CONTINUITY_AUDIT.md) records the distinct compiler
and evaluator versions.

---

## 4. General 140-Case Suite & Targeted 14-Case Common-Support Local LLM Comparison

- **Internally frozen 140-case suite** (`morph-expanded-140-v1`, status
  `externally_sourced_unestablished_independence`): `20` cases each across
  `arithmetic`, `algebra`, `linear_algebra`, `analysis`, `logic`, `topology`,
  and `dependent_higher` (`140/140` reference proofs kernel-verified with zero
  `sorry`; `140/140` minimal `checker_imports` verified).
- **Verified MORPH frontend support probes**: `24/140` Python, `23/140`
  Discourse, `15/140` TeX, and **`14/140` common across all 5 arms**
  (`arithmetic_14, 15, 16, 20`, `algebra_07, 08, 09`, `analysis_01..07`).
- **Installed local models (loopback-only)**: `qwen3.5:4b`
  (`7f3251fa6878a78a606bcb3c074283306e5ad2ea411a7774a9dd98a4bc7f2d13`, `nvfp4`),
  `llama3.1:8b` (`46e0c10c039e019119339687c3c1757cc81b9da49709a3b3924863ba87ca666e`,
  `Q4_K_M`), `qwen3.5:9b`
  (`d63f830f28d515fefea546f213fca7a75e9dd5176ef51a6deabc952d1c99a911`, `nvfp4`);
  `temp=0.1`, `seed=42`, `max_tokens_per_pass=384`, `max_passes=2`, `num_ctx=32768`.

### 4.1 Prompt-Only vs. Compiler-Only Root-Cause Analysis (`llama3.1:8b`)

In the initial 210-cell run, `llama3.1:8b` scored `0/14` on `morph_python` and
`0/14` on `morph_discourse` despite scoring `14/40` and `4/20` historically. An
internally frozen 2×2 crossed experiment (identical model/digest/compiler/budgets)
crossed `Historical_12` and `New_14` against `P_old` (historical compact grammar)
and `P_new` (prior prose `docs/MORPH_SOURCE_SPEC.md`, which omitted `Assume`,
`Therefore`, and explicit Python syntax constraints):
- On `New_14`: `morph_python` (`n=14`, non-repeated): `P_old` `5/14` vs. `P_new`
  `0/14` (`5` collapsed vs. `0` gained, exact McNemar `p = 0.0625`);
  `morph_discourse` (`n=14`, non-repeated): `P_old` `5/14` vs. `P_new` `0/14`
  (`5` collapsed vs. `0` gained, exact McNemar `p = 0.0625`). All `5/5` recovered
  discourse cases were implication theorems requiring `Assume`.
- Descriptive pooled summary across `New_14` Python+Discourse (`28` paired cells,
  repeating the `14` problems across 2 arms): `10/28` vs. `0/28` (`10` vs. `0`,
  descriptive McNemar `p = 0.00195`). Across all `40` crossed cells: `15` vs. `1`
  (descriptive `p = 0.00052`).
- **Causal conclusion**: The collapse was caused by **prompt grammar omissions**
  in the prior `docs/MORPH_SOURCE_SPEC.md` prose, not a compiler regression.

### 4.2 Before vs. After General `MORPH_SOURCE_SPEC.md` Fix (All 3 Local Models)

After adding the missing general grammar rules (`Assume`, `Therefore`, unique
step names, no `import`/loops, `==` for equality, valid `by=` names) to
[MORPH_SOURCE_SPEC.md](MORPH_SOURCE_SPEC.md) (no case-specific proof witness added;
unchanged `morph_tex` control arm):

#### Per-Model Non-Repeated Paired Results (`n=14` Common-Support Cases)

| Model | Arm | Pre (`first / final`, `/14`) | Post (`first / final`, `/14`) | Post 95% Wilson CI | Paired `0→1` / `1→0` | Exact McNemar `p` (non-repeated `n=14`) |
|---|---|---:|---:|---|---:|---:|
| `qwen3.5:4b` | `morph_python` | `3 / 4` (`28.6%`) | **`11 / 11` (`78.6%`)** | `[52.4%, 92.4%]` | `7` / `0` | **`0.0156`** |
| `qwen3.5:4b` | `morph_discourse` | `10 / 11` (`78.6%`) | **`11 / 11` (`78.6%`)** | `[52.4%, 92.4%]` | `2` / `2` | `1.000` |
| `qwen3.5:4b` | `morph_tex` (unchanged control) | `1 / 3` (`21.4%`) | `1 / 3` (`21.4%`) | `[7.6%, 47.6%]` | `0` / `0` | `1.000` |
| `llama3.1:8b` | `morph_python` | `0 / 0` (`0.0%`) | **`1 / 5` (`35.7%`)** | `[16.3%, 61.2%]` | `5` / `0` | `0.0625` |
| `llama3.1:8b` | `morph_discourse` | `0 / 0` (`0.0%`) | `1 / 1` (`7.1%`) | `[1.3%, 31.5%]` | `1` / `0` | `1.000` |
| `llama3.1:8b` | `morph_tex` (unchanged control) | `0 / 1` (`7.1%`) | `0 / 1` (`7.1%`) | `[1.3%, 31.5%]` | `0` / `0` | `1.000` |
| `qwen3.5:9b` | `morph_python` | `5 / 8` (`57.1%`) | **`8 / 9` (`64.3%`)** | `[38.8%, 83.7%]` | `3` / `2` | `1.000` |
| `qwen3.5:9b` | `morph_discourse` | `7 / 7` (`50.0%`) | **`9 / 9` (`64.3%`)** | `[38.8%, 83.7%]` | `4` / `2` | `0.6875` |
| `qwen3.5:9b` | `morph_tex` (unchanged control) | `4 / 4` (`28.6%`) | `4 / 4` (`28.6%`) | `[11.7%, 54.7%]` | `0` / `0` | `1.000` |

**Archived targeted14 protocol:** the Lean arms below received the exact target
proposition in Lean syntax and preloaded modules. These scores are not the
original `40`-problem Direct Lean whole-declaration generation benchmark. The
general grammar change above did not add a case-specific proof witness.

*(Preserved baseline Lean arms on the same `14` cases: `qwen3.5:4b` `direct_lean` `2/3`, `search_assisted_lean` `3/5`; `llama3.1:8b` `direct_lean` `0/0`, `search_assisted_lean` `2/3`; `qwen3.5:9b` `direct_lean` `1/6`, `search_assisted_lean` `8/8`.)*

#### Pooled Descriptive Summary (`n=42` Common-Support Cells = `14` Problems × `3` Models)

| Arm | First Pass (`/42` observed) | Final Pass (`/42` observed) | Unmeasured Full-Suite Conservative Lower Bound (`/420`)* | Pre → Post Paired (`0→1` / `1→0`, descriptive pooled McNemar `p`†) |
|---|---:|---:|---:|---|
| **`morph_python`** | **`20 / 42` (`47.6%`)** | **`25 / 42` (`59.5%`)** | `≥ 25 / 420` (`≥ 6.0%`) | `12 → 25` (`15` / `2`, descriptive `p = 0.00235`) |
| **`morph_discourse`** | **`21 / 42` (`50.0%`)** | **`21 / 42` (`50.0%`)** | `≥ 21 / 420` (`≥ 5.0%`) | `18 → 21` (`7` / `4`, descriptive `p = 0.549`) |
| `search_assisted_lean` (preserved) | `13 / 42` (`31.0%`) | `16 / 42` (`38.1%`) | `≥ 16 / 420` (`≥ 3.8%`, `126` cases unmeasured) | unchanged baseline |
| `direct_lean` (preserved) | `3 / 42` (`7.1%`) | `9 / 42` (`21.4%`) | `≥ 9 / 420` (`≥ 2.1%`, `126` cases unmeasured) | unchanged baseline |
| `morph_tex` (unchanged control) | `5 / 42` (`11.9%`) | `8 / 42` (`19.0%`) | `≥ 8 / 420` (`≥ 1.9%`) | `8 → 8` (`0` / `0`, `p = 1.000`) |

\* Conservative lower bounds assume `0` passes on the `126` unmeasured cases outside the `14`-case common-support slice; they are **not** observed full-suite pass rates.
† Descriptive only: pooling across `3` models repeats the same `14` problems and does not satisfy i.i.d. McNemar independence.

---

## 5. Artifact Provenance, Original vs. Sanitized SHA-256 Digests, and Availability

All `18` public reproducibility artifacts are indexed in
[benchmarks/reproducibility/manifest.json](../benchmarks/reproducibility/manifest.json)
and verified end-to-end (file hashes, zero PII/path leaks, and rerun aggregate
counts/McNemar `p`-values) by
[benchmarks/verify_reproducibility.py](../benchmarks/verify_reproducibility.py).
Three files are sanitized/derived (`sanitized = true`); their **original**
archived SHA-256 (or derivation provenance) and **public sanitized** SHA-256
are both recorded below. For
local LLM result JSONs, both the **file SHA-256** and the runner's internal
`results_sha256` payload digest are reported.

| Public Artifact | Status | Original SHA-256 | Public / Sanitized SHA-256 |
|---|---|---|---|
| [benchmarks/models.json](../benchmarks/models.json) | Original | `08c5fd7529c610db205caad1bc79898529bc6afc2439ea2468f2f1c4e5dfbe55` | identical |
| [docs/MORPH_SOURCE_SPEC.md](MORPH_SOURCE_SPEC.md) (post-spec-fix) | Original | `20d4e3194f02f3363385a46e1cdec947db350feea8bcf02e94b86bf2b42ddb43` | identical (`pre-fix` snapshot: `8f5948a40a9f89c444a78b58b8976df85878ca952a20dae2019ec77001e16c1e`) |
| [suite_140/cases_v1.json](../benchmarks/reproducibility/suite_140/cases_v1.json) (`140` cases) | Original | `b392d65322aaf24bd7caaf000ceb431fff8a641eff90177ad66e462a1bcc60a5` | identical |
| [targeted_14/cases_v1.json](../benchmarks/reproducibility/targeted_14/cases_v1.json) (`14` cases) | Original | `be5f3f1b36192408c0250f33d64028cc4c5bb757ded9dc3aa97c152fdcb0cb27` | identical |
| [targeted_14/results_14_common.json](../benchmarks/reproducibility/targeted_14/results_14_common.json) (`210` records) | Original | `10d9ca57c6033ca33e469faee31c96fdacebb3fb53cdc7f647ea68f47a14315d` (payload `results_sha256`: `e4875b9d41aecb87f0551171b7c4c61bb8e8583e841de00599b41c29b1b47cf7`) | identical |
| [targeted_14_specfix_v2/results_14_morph_specfix_v2.json](../benchmarks/reproducibility/targeted_14_specfix_v2/results_14_morph_specfix_v2.json) (`126` records) | Original | `340f24aebfbad5c15ee4cac8ed90e308d1031afef7bd7ad741125b735e758e84` (payload `results_sha256`: `c6bda21e5d4584f3c0c330e78979dd391c0205b4c1524d1110716f82d3822138`) | identical |
| [theory_ablations/theory_benchmark_v1.sanitized.json](../benchmarks/reproducibility/theory_ablations/theory_benchmark_v1.sanitized.json) | **Sanitized** (local paths & label redacted) | `36e0622446e3627f67333c8f51f5d52d6c1a4f1974a60cfdd1003e808bcd4c9b` | `f6ffd0bc7e7a253b233701d81db990c558a0306089913461dfe730e583e5815c` |
| [theory_ablations/results_ABC.sanitized.json](../benchmarks/reproducibility/theory_ablations/results_ABC.sanitized.json) | **Sanitized** (`4` traceback paths redacted) | `d0b70a0f19c5f365ecc9bedef8488934efe1a6f5e246ac16434b3a7779bb932a` | `dd6fd1ea948d92728c6eeafb7f1df57560ba38d41fcf9e871989586d73fabdd1` |
| [theory_ablations/results_DE.json](../benchmarks/reproducibility/theory_ablations/results_DE.json) | Original | `282a517dd4c6f371de7216d575abeee8a957de9f000202b2e4d0b18cb5651f72` | identical |
| [theory_ablations/theory_benchmark_heldout_v2.json](../benchmarks/reproducibility/theory_ablations/theory_benchmark_heldout_v2.json) | Original | `a9cff7e7f163807049d8653470006abdfe86ed23bbe7168f1225f20dbe2a4e81` | identical |
| [theory_ablations/results_v2_and_heldout.json](../benchmarks/reproducibility/theory_ablations/results_v2_and_heldout.json) | Original | `bfb35c7784e49e0791a61ca70bd155085b48e9d89ab2724593affa211c037140` | identical |
| [llama_rca/rca_design_v1.json](../benchmarks/reproducibility/llama_rca/rca_design_v1.json) | Original | `2b4efcf25824291af067b2e3ddb0d72ad615c19b03697f044987f61f268f6e30` | identical |
| [llama_rca/rca_results_v1.json](../benchmarks/reproducibility/llama_rca/rca_results_v1.json) | Original | `2a472d8f406ec8ec0f7dd09d5e61c005ed0744c9d07b1a421fbd383057cc963d` | identical |
| [historical_exact_v2/summary_240.json](../benchmarks/reproducibility/historical_exact_v2/summary_240.json) (`240` records) | **Sanitized summary** (aggregated from `240` per-case JSONs) | derived from `240` archived `exact-v2` files | `4770b8169b8d5e792c00898b85e39122b0741bfb69f7b20a40ac383ce63682f5` |
| [expanded_local_v2/cases.json](../benchmarks/expanded_local_v2/cases.json) (`240` general-math cases) | Original | `d92035ea534a0412cd56c95176feedce93682ef68b2fc10e9abb74144cf780c4` | identical |
| [expanded_local_v2/results.json](../benchmarks/expanded_local_v2/results.json) (`288` model requests + `240` native refs) | Original (raw responses excluded) | `83c27aecb24a920b7229fc6c2d0cda5129afd388be202a2ded80b08ab67aea15` | identical |

### Explicitly Unavailable / Non-Vendored Artifacts

- **Raw per-pass local LLM response captures** (pilot capture v5, targeted-14 raw completions, Llama 2×2 RCA raw completions): **privately archived, not redistributed** by repository policy. All per-record verification statuses, diagnostic codes, token/time metrics, and source SHA-256 digests are preserved in the public JSON files above.
- **Local Ollama model weights** (`qwen3.5:4b`, `qwen3.5:9b`, `llama3.1:8b`): multi-gigabyte third-party weights are not vendored in git; exact digests are pinned in [benchmarks/models.json](../benchmarks/models.json).
- **Pinned isolated Mathlib checkout** (`56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `v4.35.0`): external repository configured via `MORPH_LEAN_WORKSPACE`.
- **Pre-theory baseline worktree (`2b07517`)**: public commit on `origin/main`; create a local git worktree at `2b07517` to rerun paired pre-theory comparisons.

### Publicly Reproducible Commands (Included in Repository)

```sh
# 1. Build Lean 4 formal library (27 modules, 363 audited theorem declarations)
lake build Morphed

# 2. Run repo-wide axiom & forbidden-construct audit
python3 scripts/audit_axioms.py

# 3. Run deterministic Python/Lean regression & adversarial test suite (369 tests with pinned Mathlib)
python3 -m unittest discover -s tests -p 'test_*.py'

# 4. Verify all 18 v0.8.0 reproducibility artifact hashes, privacy rules, and rerun aggregate metrics
python3 benchmarks/verify_reproducibility.py

# 5. Run public deterministic theory-ablation checks (DAG sharing without Lean, or full with Lean)
python3 benchmarks/run_theory_ablations.py --dag-only
python3 benchmarks/run_theory_ablations.py

# 6. Run locked 240-case general mathematics pre-release benchmark (requires local Ollama + pinned Mathlib + baseline checkout)
python3 benchmarks/run_general_local.py generate /path/outside/repo/model-responses.jsonl
python3 benchmarks/run_general_local.py evaluate /path/outside/repo/model-responses.jsonl /path/to/a697d75 /path/to/local/mathlib /tmp/general_results.json
```

---

## Archived V2 General Mathematics Pre-Release Benchmark

This section preserves the earlier V2 snapshot: the candidate compiler
fingerprint is `0a0caeea439da469cdc4feda09aaa1f859814af68c6687405f0ce7b7a5025070`
in [results.json](../benchmarks/expanded_local_v2/results.json). Its results do
not describe the latest working tree or the original `40`-problem replay.

To evaluate the then-unreleased theory-first extensions without private-research
contamination, we locked a **240-case general mathematics corpus**
(`morph-general-mathematics-240-v1`, [lock.json](../benchmarks/expanded_local_v2/lock.json),
[cases.json](../benchmarks/expanded_local_v2/cases.json),
[results.json](../benchmarks/expanded_local_v2/results.json)) covering `40` cases
each in **logic**, **dependent types**, **linear algebra**, **topology**,
**round trips**, and **mixed general mathematics** (`120` true propositions +
`120` paired false propositions).

### 1. Deterministic Coverage (Separated from Model Performance)

- **Native reference verification**: **`240 / 240`** verified in pinned Lean
  `4.35.0` + Mathlib `56a00585` (`120 / 120` positive propositions proved,
  `120 / 120` false propositions refuted, `0` unclean axiom profiles).
- **Full regression & integration suite**: **`369 / 369`** tests pass against
  pinned Mathlib (including `R5`/`R6` Schur complement tests under the `120s`
  Mathlib verification budget and partial-output timeout fail-closed test).
- **Lean 4 formal library**: **`27` modules, `363 / 363`** audited top-level
  `theorem` declarations (`0` `lemma`, `0` `sorryAx`, `0` custom axioms),
  including `MorphScopedLogic`, `MorphDependentExtension`,
  `MorphNatWireRoundtrip`, and `MorphIndependentAudit`.
- **Frozen `140`-case supplied frontend probes (paired `a697d75` vs. candidate)**:
  `56 / 62` exact acceptances (`22/24` Python, `21/23` Discourse, `13/15` TeX),
  `0` false acceptances, `0` gains, `0` regressions (`358` case/frontend pairs
  unprobed).

### 2. Matched Local LLM Evaluation (`288` Single-Pass Requests, Zero Postselection)

A predeclared stratified subset of **`48` cases** (`8` per domain: `4` positive,
`4` false) was evaluated across all `3` pinned local Ollama models
(`qwen3.5:4b`, `qwen3.5:9b`, `llama3.1:8b`, runtime `0.40.21`) with `max_passes=1`
(`288` total requests: `144` Direct Lean + `144` MORPH). **Identical MORPH
responses** were compiled and audited in both the baseline (`a697d75`) and
candidate compiler arms (`30` unique kernel audits total; raw responses kept
private outside git).

| Arm | Positive Accepted (`/72`) | False Accepted (`/72`, Lower Is Better) | Dominant Failure Modes (Positive `/72`) |
|---|---:|---:|---|
| **Direct Lean (`native`)** | **`10 / 72` (`13.9%`)** | **`0 / 72` (`0.0%`)** | `55` `native_body_outside_protocol`, `6` `kernel_or_elaboration_failure`, `1` `empty_or_malformed` |
| **Old MORPH (`a697d75`)** | `0 / 72` (`0.0%`) | **`0 / 72` (`0.0%`)** | `38` `OPEN`, `19` `abstained`, `10` `wrong_theorem_name`, `5` `empty_or_malformed` |
| **V2 candidate MORPH** | `0 / 72` (`0.0%`) | **`0 / 72` (`0.0%`)** | `38` `OPEN`, `19` `abstained`, `10` `wrong_theorem_name`, `5` `empty_or_malformed` |

Per-model positive acceptance (`/24` each):
- `qwen3.5:9b`: Direct Lean `9/24`, Old MORPH `0/24`, V2 candidate MORPH `0/24`.
- `qwen3.5:4b`: Direct Lean `1/24`, Old MORPH `0/24`, V2 candidate MORPH `0/24`.
- `llama3.1:8b`: Direct Lean `0/24`, Old MORPH `0/24`, V2 candidate MORPH `0/24`.

Paired Old vs. V2 candidate MORPH transitions on identical MORPH responses:
- Positive (`n=72`): `0→1: 0`, `1→0: 0`, `0→0: 72`, `1→1: 0`.
- Negative (`n=72`): `0→1: 0`, `1→0: 0`, `0→0: 72`, `1→1: 0` (`0` false acceptances).

**Disclosed limitation & negative finding**: On this broad single-pass general
mathematics corpus (which spans dependent types, linear algebra, topology, and
mixed Mathlib statements largely outside that candidate's forward frontend
grammars), **Direct Lean (`10/72`) outperformed both Old and V2 candidate MORPH (`0/72`)**
on positive propositions, while all three arms maintained **`0/72` false
acceptances** on false propositions. The theory-first extensions strengthen
formal metatheory, terminal Python assumption telescopes, opt-in structured
reverse statement transport, and Mathlib timeout diagnostics, but do **not**
yield single-pass forward LLM synthesis gains on the measured V2 general Mathlib probe.

---

## Archived V4 3-Way Experiment (`primary_supported_v4`, Target-Supplied Proof Generation)

To measure performance within MORPH's then-documented executable
forward support (excluding unsupported domains like `Matrix`, `Fin`, `Sigma`,
`Set`, `IsOpen`, `IsClosed`, and `List`, which are reported separately in the
V2/V3 safety/diagnostic suites above), we prospectively locked `30` new
general-mathematics cases ([lock.json](../benchmarks/primary_supported_v4/lock.json),
[cases.json](../benchmarks/primary_supported_v4/cases.json),
[results.json](../benchmarks/primary_supported_v4/results.json),
`sha256: 18804ee1ea441f9d1d1782697864bb8a345cc12edeff8333666de55a853d5120`),
classified **before inference** by construct coverage:
- **`common_support`** (`16` positive: `6` Python, `5` Discourse, `5` TeX) — executable in both `v0.8.0` (`a697d75`) and V4 candidate MORPH.
- **`expanded_support`** (`8` positive: Python direct-assumption scoped logic telescopes) — newly executable in V4 candidate MORPH.
- **`negative_control`** (`6` paired false propositions: `2` Python, `2` Discourse, `2` TeX).

**Protocol and snapshot:** [V4 prompts](../benchmarks/primary_supported_v4/prompts.json)
supplied the exact Lean proposition to every arm, preloaded Mathlib modules for
Direct Lean, and allowed Direct Lean to return a bare `by` body. This is proof
generation with a supplied Lean target, not original-suite whole-Lean synthesis.
The archived V4 candidate compiler fingerprint is
`155152ff1ce981c2715935cceee09c83cf4f2809befba59b601c986014377bc6`
([lock](../benchmarks/primary_supported_v4/lock.json)). The separately constructed
V4 cases and results do not replace or extend the original `40`-problem score.

**Environment & budget**: Local Ollama `0.40.21` (`qwen3.5:4b`, `llama3.1:8b`,
`qwen3.5:9b`, exact SHA-256 digests in [benchmarks/models.json](../benchmarks/models.json)),
pinned Lean `v4.35.0` / Mathlib `56a00585`, `temperature=0.1`, `seed=42`,
`max_tokens=384`, `num_ctx=32768`, `max_passes=1`, `270` total requests, `183`
unique kernel audits, zero retries, zero postselection. Direct Lean used a
full-theorem (`theorem`/`lemma`/`example`) + bare `by`-body extractor with exact
statement, kernel, and axiom gates.

### 1. Deterministic Positive Controls (`24 / 24` Verified in V4 candidate MORPH)

- `common_support`: **`16 / 16`** (`v0.8.0` `a697d75`) → **`16 / 16`** (V4 candidate MORPH; `0` regressions).
- `expanded_support`: **`0 / 8`** (`v0.8.0` `a697d75`, emitted `nlinarith`) → **`8 / 8`** (V4 candidate MORPH, emits `exact <h>`).

### 2. Archived 3-Way Accuracy & Secondary Same-Response Compiler Ablation

| Stratum | Model | Direct Lean (V4) | MORPH `v0.8.0` (`a697d75`) | V4 candidate MORPH | Secondary Ablation (`cur_prompt` + `a697d75`) |
|---|---|---:|---:|---:|---:|
| **`common_support`** | `qwen3.5:4b` | `11 / 16` | `1 / 16` | `6 / 16` | `6 / 16` |
| | `llama3.1:8b` | `5 / 16` | `0 / 16` | **`10 / 16`** | `10 / 16` |
| | `qwen3.5:9b` | `5 / 16` | `0 / 16` | **`16 / 16`** | `16 / 16` |
| | **Pooled (`/48`)** | `21 / 48` (`43.8%`) | `1 / 48` (`2.1%`) | **`32 / 48` (`66.7%`)** | `32 / 48` (`66.7%`) |
| **`expanded_support`** | `qwen3.5:4b` | **`8 / 8`** | `0 / 8` | `1 / 8` | `0 / 8` |
| | `llama3.1:8b` | `3 / 8` | `0 / 8` | **`5 / 8`** | `0 / 8` |
| | `qwen3.5:9b` | **`8 / 8`** | `0 / 8` | `5 / 8` | `0 / 8` |
| | **Pooled (`/24`)** | **`19 / 24` (`79.2%`)** | `0 / 24` (`0.0%`) | `11 / 24` (`45.8%`) | `0 / 24` (`0.0%`) |
| **`all_positive`** | `qwen3.5:4b` | **`19 / 24`** | `1 / 24` | `7 / 24` | `6 / 24` |
| | `llama3.1:8b` | `8 / 24` | `0 / 24` | **`15 / 24`** | `10 / 24` |
| | `qwen3.5:9b` | `13 / 24` | `0 / 24` | **`21 / 24`** | `16 / 24` |
| | **Pooled (`/72`)** | `40 / 72` (`55.6%`) | `1 / 72` (`1.4%`) | **`43 / 72` (`59.7%`)** | `32 / 72` (`44.4%`) |
| **`negative_control`** | **All 3 Models (`/18`)** | **`0 / 18` (`0.0%`)** | **`0 / 18` (`0.0%`)** | **`0 / 18` (`0.0%`)** | **`0 / 18` (`0.0%`)** |

### 3. Paired Discordances, UTF-8 Bytes, Tokens & Latency

- **Direct Lean vs. V4 candidate MORPH (`all_positive`, `n = 72`)**: `21` both,
  **`22` MORPH-only wins** (`20` common, `2` expanded), **`19` Direct-only wins**
  (`9` common, `10` expanded), `10` neither.
- **`v0.8.0` vs. V4 candidate MORPH (`all_positive`, `n = 72`)**: `1` both, `42`
  passes only in the V4 candidate (`31` common, `11` expanded), `0` regressions, `29` neither.
- **Secondary same-response compiler ablation (`a697d75` vs. V4 candidate on identical
  V4 candidate MORPH responses)**: **`+11` pure compiler `0→1` gains** (all in
  `expanded_support`: `llama3.1:8b` `5`, `qwen3.5:9b` `5`, `qwen3.5:4b` `1`),
  `0` regressions.
- **Matched verified UTF-8 bytes & tokens (`n = 21` pairs where BOTH Direct Lean
  and V4 candidate MORPH verified; smaller bytes does NOT imply correctness)**:
  - MORPH input source: median **`119` B**, total `2,543` B.
  - Direct Lean full declaration (same imports/header policy): median **`148` B**, total `3,164` B (median ratio `morph_src / direct_lean = 0.775×`).
  - MORPH emitted Lean (includes metadata, `#check`, `#print axioms`, `subject_stmt_iff`): median **`745` B**, total `16,285` B (median ratio `emitted_lean / direct_lean = 5.008×`).
  - Raw response bytes: median `133` B (MORPH) vs. `95` B (Direct); completion tokens: median `48` (MORPH) vs. `39` (Direct).
- **Median generation latency & completion tokens (all `30` cases per model)**:
  - `qwen3.5:4b`: Direct `4.44s` (`42.0` tok) | `v0.8.0` `0.80s` (`2.0` tok, mostly abstentions) | V4 candidate `4.45s` (`43.5` tok).
  - `llama3.1:8b`: Direct `6.27s` (`44.0` tok) | `v0.8.0` `7.12s` (`51.5` tok) | V4 candidate `7.32s` (`50.0` tok).
  - `qwen3.5:9b`: Direct `4.66s` (`39.0` tok) | `v0.8.0` `6.08s` (`53.0` tok) | V4 candidate `5.27s` (`49.5` tok).

---

## Reverse Kernel Certificate DAG Hardening A/B Benchmark (2026-12-19)

Controlled paired A/B comparison of frozen baseline `90855e16dd7094e8474bd6e901d8a70e5af5c306` (`A`) vs. the hardened reverse kernel-certificate renderer (`B`) on identical overlays, isolated subprocesses, alternating `A/B` order, separate uninstrumented timing and memory trials, `22` renderer fixtures (`6` real Mathlib proof DAGs, `8` synthetic strata, `8` bounded adversarial cases), and `3` end-to-end Mathlib kernel certification theorems:

- **Equivalence & parity**: `15 / 15` mutually accepted renderer cases and `3 / 3` end-to-end kernel certification theorems (`generic_replay`, `tensor_add_replay`, `ring_poly`) are **byte-for-byte identical** (`output_sha256`, `fresh[0]`, `generated_lean` SHA-256, and kernel receipts); `0` old-only acceptances; `1` new-only acceptance (`adv_deep_proj_1500`, where baseline hit `RecursionError` and candidate succeeded iteratively in `14.17 ms`).
- **Real Mathlib proof DAGs**: `real_ring_poly` (`499` nodes, `1.34 MB` output) improved `1.062 s -> 0.364 s` (`2.92×`, P95 `5.985 s -> 0.367 s`) and `real_linarith_chain` (`484` nodes) improved `0.470 s -> 0.163 s` (`2.88×`), trading `+2.72 MB` / `+1.13 MB` peak `tracemalloc` from explicit iterative frames and leaf caching; tiny `5–35`-node DAGs incur `+39–53 µs` fixed preflight overhead. End-to-end Lean replay times (`~31–55 s`) showed no regression.
- **Bounded adversarial cases**: `adv_binop_diamond_22_10mb` (`25.83 s -> 0.69 ms`, `37,711×`, `11.1 KB` peak), `adv_open_selfapp_22_10mb` (`23.86 s -> 0.32 ms`, `74,805×`, `9.6 KB` peak), `adv_open_lam_barrier_25` (baseline `3/3` timeouts at `15 s` -> `20.4 ms`, `219 KB` peak), `adv_alias_level_diamond_20` (`1.55 s` / `31.5 MB` -> `7.7 ms` / `26.9 KB`).
- **Qualified scope**: Measured on `Apple M3 Ultra` (`macOS 27.2.1`, Python `3.15.2`, isolated Mathlib Lean `v4.35.0`); full raw samples, fixture hashes, and trade-offs are in [DAG_HARDENING_BENCHMARK_20261219.md](DAG_HARDENING_BENCHMARK_20261219.md), [results_20261219.json](../benchmarks/dag_hardening_ab/results_20261219.json), and [run_dag_hardening_ab.py](../benchmarks/dag_hardening_ab/run_dag_hardening_ab.py).
