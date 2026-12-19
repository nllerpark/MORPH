# Round 7 Current-Compiler Same-Saved-Response Replay Completion Report (2026-12-18)

## 1. Scope and Methodology

- **Comparison kind**: Offline same-saved-response compiler replay only (`new_llm_calls = 0`). No new model inference, no altered prompts/imports/hints, no timeout or budget changes (`COMPILE_TIMEOUT = 45s`, `max_local_repairs = 2`).
- **Locked input corpus** (verified via frozen `check_round7_lock.verify_inputs` at preflight, replay entry, and replay end):
  - `1,088` total archived Round 7 attempts across `40` frozen problems (`T01`–`T40`) × `3` pinned local models (`qwen3.5:4b`, `llama3.1:8b`, `qwen3.5:9b`).
  - `454` native Direct Lean attempts (`A_direct_lean = 232`, `B_assisted_lean = 222`) from `round7_replay.json` preserved untouched without rerun.
  - `634` MORPH attempts (`C_morph_python = 229`, `E_morph_discourse = 225`, `D_morph_tex = 180` from `round7_tex_extension_v2/full_results.json`), deduplicating to `579` unique compiler/checker/environment-bound cache keys (`C = 214`, `E = 203`, `D = 162`).
- **Reporting discipline**:
  - Results are reported **per model × per arm** only (no pooled headline).
  - `historical_retry_union` aggregates existing archived turns (`T0 ∪ T1`) and is explicitly **not** fresh `pass@2`.
  - Strict acceptance is recomputed from `status == "PROVED"`, `statement_preserved is True`, nonempty `emitted_lean` and `name`, and the exact matching in-range `audit.variant` check (`kernel and exact and clean`).

---

## 2. Cryptographic Provenance and Live Environment

| Artifact / Pin | Path (relative to repo root) | SHA-256 / Fingerprint |
|---|---|---|
| Immutable compiler snapshot (`source_fingerprint`) | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/snapshot/` | `aa684811d63f3450323b30e9ac40b908417512e00e02c87c2f854783d507e6e8` |
| Snapshot manifest | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/snapshot/snapshot_manifest.json` | `475ddbffd1627967c0def791823058a6c2ca5a6ce3e8a623d9b5c3610718ac66` |
| Replay runner (`start == end`) | `benchmarks/continuity_repair/replay_current_incremental.py` | `87d465aec40149848ddc95ae3b760edeec694b0ce8b74f9b08b69241af5b9c68` |
| Frozen input lock checker | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/frozen_helpers/check_round7_lock.py` | `0695f87031d9737e6a42dd42e355928602d4f8c3c9d47a1a1bd0b62327da5798` |
| Preflight manifest | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/preflight_manifest.json` | `6c80c779ffb16cf84a68ab24fb2caf63224d3fde2ee4c9942101794499821ee3` |
| Bounded pilot results (`63` attempts) | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/pilot_replay_results.json` | `4cd5f6ee7f5f3277f5a57dc7c5f42723d79503feee6885421b347dc79dbdd478` |
| Root pilot review receipt | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/pilot_review.json` | `04ade56c09b7b0b15b43c30ded65676510fc9f766a0cf3396432eb26dd7013e9` |
| Full replay results (`634` attempts) | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/full_replay_results.json` | `9276dfcecd120b83a8b3adea5bd677f738e9bd1e9176e55958171a756815325a` |
| Independent result auditor | `benchmarks/continuity_repair/verify_completed_replay.py` | `e79ac7db736636ac3baeddf7f524d6a2c1d812eb3b3aef4ce2dd06bc82a89fd1` |
| Independent full audit receipt | `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/independent_full_result_audit.json` | `352d2efee9762e2ed1aa2b2233eb273dac8d12e41393ccb588a9f1c62d377322` |

- **Live Lean & Mathlib environment** (queried at preflight, replay entry, and replay end):
  - Workspace: `/private/tmp/morph-mathlib-isolated`
  - `lean-toolchain`: `leanprover/lean4:v4.35.0`
  - `lake env lean --version`: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`
  - Mathlib git HEAD: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Baseline compiler fingerprints**:
  - `v080`: `ee71e5f9ed9677e2922af7a8e4655bce52d24aa3dd6c2ac409d8dfd138a67085`
  - `prev_current` (`round7_replay.json` for `C`/`E`): `66eb580e232102ca437e23fe6827309cedbbe57f47888da98690f7dd50e10b0e`
  - `prev_current` (`round7_tex_extension_v2` for `D`): `4770e5a06f33808ab1f6a3186cae0207e7bdd31559e38c24fdc1159f9f29255d`
  - `new_current` (immutable snapshot): `aa684811d63f3450323b30e9ac40b908417512e00e02c87c2f854783d507e6e8`

---

## 3. Independent Full Result Audit

Executed once after full replay completion (exit code `0`, zero Lean/LLM calls):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 benchmarks/continuity_repair/verify_completed_replay.py --root . --phase full
```

Exact output saved to `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/independent_full_result_audit.json`:

```json
{
  "ok": true,
  "phase": "full",
  "result_sha256": "9276dfcecd120b83a8b3adea5bd677f738e9bd1e9176e55958171a756815325a",
  "runner_sha256": "87d465aec40149848ddc95ae3b760edeec694b0ce8b74f9b08b69241af5b9c68",
  "compiler_fingerprint": "aa684811d63f3450323b30e9ac40b908417512e00e02c87c2f854783d507e6e8",
  "observations": 634,
  "unique_cache_entries": 579,
  "accepted_attempts": 139,
  "new_llm_calls": 0,
  "compiled_fresh_reported": 13,
  "cache_hits_reported": 621,
  "tables_independently_recomputed": true
}
```

---

## 4. Transient Timeout Disclosure and Recovery Audit Trail

1. **Initial fail-closed stop at `616/634` (`2026-12-18T01:22:56Z`)**:
   - The root-launched `--full` process (PID `35746`) stopped fail-closed on `qwen3.5:4b | D_morph_tex | T32 | T0` (`cache_key`: `3ea50530d30ac65e7a857fa8e14596c5ff42d01b18d8085865f2da4616d0b5ca`) due to `VERIFICATION_TIMEOUT: Lean 4 verification exceeded 45s timeout.`
   - All other `566` cache entries in `eval_cache/` had zero timeouts or infra errors.
2. **Quarantine and host-load diagnosis (`01:26–01:28Z`)**:
   - The single timed-out cache entry was moved outside `eval_cache/` to `timeout_quarantine_20261218/3ea50530d30ac65e7a857fa8e14596c5ff42d01b18d8085865f2da4616d0b5ca.timed_out.json` (`sha256`: `6fbfc26a7fc6de23e664fda8f5a740870c997ca0a5576b104561d897d4d74f9d`), and `infra_error_evidence.json` (`sha256`: `a379976bf45f1d177cd0b7db87aab9af77caa48ad5bfa78717122f0017d81cac`) was preserved alongside `quarantine_manifest.json`.
   - Host load at the time was severely saturated (`loadavg` `76.88 → 98.59` on 32 CPUs, `72` runnable processes including `16` concurrent unrelated `lean`/`lake` processes). An isolated single-case `T32` replay under that load (`timeout_quarantine_20261218/t32_isolated_replay.json`) also timed out at 45s (`compile_wall_s = 47.48s`), and execution stopped without resuming.
3. **Recovered-load retry and clean completion (`02:06–02:09Z`)**:
   - After host load recovered (`loadavg` `9.15 → 8.14` on 32 CPUs), a single isolated `T32` replay under the unchanged 45s protocol (`timeout_quarantine_20261218/t32_isolated_replay_recovered_load.json`) succeeded cleanly (`status: PROVED`, `compile_wall_s = 28.88s`, `audit_wall_s = 21.81s`, `kernel = exact = clean = true`, `verifier_timeouts_seconds = [45]`).
   - Resuming the unchanged `--full` runner reused all `566` clean cache entries (`cache_hits = 621`, `compiled_fresh = 13`, `wall_seconds = 133.0s`, `0` duplicate completed compiles, `0` LLM calls, `0` infra errors) and passed `verify_completed_replay.py --phase full` (`ok: true`, exit `0`).

---

## 5. Per-Model × Per-Arm Replay Results (40 Cases Each)

### 5.1 MORPH First-Attempt (`first_pass_t0`, `turn == 0`)

| Model | Arm | Cells | Attempts | `v080` | `prev_current` | `new_current` | vs `v080` (overlap / gains / losses) | vs `prev_current` (overlap / gains / losses) |
|---|---|---:|---:|---:|---:|---:|---|---|
| `qwen3.5:4b` | `C_morph_python` | 40 | 79 | 1 | 1 | 1 | `1` / `[]` / `[]` | `1` / `[]` / `[]` |
| `qwen3.5:4b` | `E_morph_discourse` | 40 | 79 | 1 | 1 | 1 | `1` / `[]` / `[]` | `1` / `[]` / `[]` |
| `qwen3.5:4b` | `D_morph_tex` | 40 | 69 | 11 | 11 | **17** | `11` / `[T13, T21, T23, T24, T32, T39]` / `[]` | `11` / `[T13, T21, T23, T24, T32, T39]` / `[]` |
| `llama3.1:8b` | `C_morph_python` | 40 | 76 | 4 | 4 | 4 | `4` / `[]` / `[]` | `4` / `[]` / `[]` |
| `llama3.1:8b` | `E_morph_discourse` | 40 | 75 | 5 | 5 | 5 | `5` / `[]` / `[]` | `5` / `[]` / `[]` |
| `llama3.1:8b` | `D_morph_tex` | 40 | 65 | 14 | 15 | **15** | `14` / `[T30]` / `[]` | `15` / `[]` / `[]` |
| `qwen3.5:9b` | `C_morph_python` | 40 | 74 | 6 | 6 | 6 | `6` / `[]` / `[]` | `6` / `[]` / `[]` |
| `qwen3.5:9b` | `E_morph_discourse` | 40 | 71 | 9 | 9 | 9 | `9` / `[]` / `[]` | `9` / `[]` / `[]` |
| `qwen3.5:9b` | `D_morph_tex` | 40 | 46 | 30 | 34 | **34** | `30` / `[T30, T31, T32, T34]` / `[]` | `34` / `[]` / `[]` |

### 5.2 MORPH Stored-Attempt Union (`historical_retry_union`, **NOT fresh `pass@2`**)

| Model | Arm | Cells | Attempts | `v080` | `prev_current` | `new_current` | vs `v080` (overlap / gains / losses) | vs `prev_current` (overlap / gains / losses) |
|---|---|---:|---:|---:|---:|---:|---|---|
| `qwen3.5:4b` | `C_morph_python` | 40 | 79 | 6 | 6 | 6 | `6` / `[]` / `[]` | `6` / `[]` / `[]` |
| `qwen3.5:4b` | `E_morph_discourse` | 40 | 79 | 3 | 3 | 3 | `3` / `[]` / `[]` | `3` / `[]` / `[]` |
| `qwen3.5:4b` | `D_morph_tex` | 40 | 69 | 18 | 18 | **25** | `18` / `[T08, T12, T13, T24, T32, T34, T39]` / `[]` | `18` / `[T08, T12, T13, T24, T32, T34, T39]` / `[]` |
| `llama3.1:8b` | `C_morph_python` | 40 | 76 | 7 | 7 | 7 | `7` / `[]` / `[]` | `7` / `[]` / `[]` |
| `llama3.1:8b` | `E_morph_discourse` | 40 | 75 | 9 | 9 | 9 | `9` / `[]` / `[]` | `9` / `[]` / `[]` |
| `llama3.1:8b` | `D_morph_tex` | 40 | 65 | 15 | 16 | **16** | `15` / `[T30]` / `[]` | `16` / `[]` / `[]` |
| `qwen3.5:9b` | `C_morph_python` | 40 | 74 | 12 | 12 | 12 | `12` / `[]` / `[]` | `12` / `[]` / `[]` |
| `qwen3.5:9b` | `E_morph_discourse` | 40 | 71 | 20 | 20 | 20 | `20` / `[]` / `[]` | `20` / `[]` / `[]` |
| `qwen3.5:9b` | `D_morph_tex` | 40 | 46 | 31 | 35 | **35** | `31` / `[T30, T31, T32, T34]` / `[]` | `35` / `[]` / `[]` |

### 5.3 Preserved Native Direct Lean Baselines (from `round7_replay.json`, Untouched)

| Model | Arm | Cells | Attempts | `first_pass_t0` | `historical_retry_union` (NOT fresh `pass@2`) |
|---|---|---:|---:|---:|---:|
| `qwen3.5:4b` | `A_direct_lean` | 40 | 79 | 3 | 3 |
| `qwen3.5:4b` | `B_assisted_lean` | 40 | 80 | 8 | 14 |
| `llama3.1:8b` | `A_direct_lean` | 40 | 79 | 1 | 1 |
| `llama3.1:8b` | `B_assisted_lean` | 40 | 77 | 3 | 5 |
| `qwen3.5:9b` | `A_direct_lean` | 40 | 74 | 6 | 11 |
| `qwen3.5:9b` | `B_assisted_lean` | 40 | 65 | 15 | 20 |

---

## 6. Summary and Claim Boundaries

- **Zero regressions**: Across all `634` replayed MORPH attempts (`9` model × arm cells), `new_current` has **0 losses** relative to both `v080` and `prev_current` on both `first_pass_t0` and `historical_retry_union`.
- **Same-saved-response compiler gains**:
  - Relative to `prev_current`, all gains occur in `qwen3.5:4b | D_morph_tex`: `+6` on `first_pass_t0` (`11/40 → 17/40`: `T13, T21, T23, T24, T32, T39`) and `+7` on `historical_retry_union` (`18/40 → 25/40`: `T08, T12, T13, T24, T32, T34, T39`), driven by general anonymous `Since` support and TeX/emitter fixes on identical saved responses.
  - Relative to `v080`, `D_morph_tex` gains are `+6` / `+7` (`qwen3.5:4b`), `+1` / `+1` (`llama3.1:8b`, `T30`), and `+4` / `+4` (`qwen3.5:9b`, `T30, T31, T32, T34`).
  - `C_morph_python` and `E_morph_discourse` are unchanged on identical saved responses (`0` gains, `0` losses across all three models).
- **Boundaries**: This report measures offline same-saved-response compiler replay only (`0` new LLM calls). It does not evaluate fresh end-to-end generation, new prompt variants, or fresh `pass@2` repair dynamics.
