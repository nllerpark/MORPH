# Round 7 benchmark recovery — 2026-12-18

## Confirmed recovery

The changed-protocol `fair_3way_round7_v1` run is stopped at **53/240 cells**; its completed pilot has 24 cells. A fresh process-list check found no running `run_fair_3way` process. The CLI was invoked with `--full` after retirement and exited immediately with the retirement reason, before inference. The original runner is preserved as `runner_at_retirement.py` inside its diagnostic bundle; prior result files remain intact.

The restored reference is the frozen Round 7 T01–T40 with original per-arm requests, full model-authored Direct Lean sources/imports, and unchanged budgets. No new model request was made during this recovery.

## Direct Lean anomaly: observed, not inferred

The following experiment reused the four actual Qwen 4B pilot responses, preserving every model-authored import and proof. It executed standalone `lake env lean --stdin` with the original 45-second limit in Lean 4.35.0 / Mathlib 56a00585.

| Case | Retired evaluator with full Mathlib | Same saved source, authored imports only | Observation |
|---|---|---|---|
| T01 | Accepted | Failed | `Mathlib.Data.Real.Basic` does not supply the used `ring` tactic in the pinned environment. |
| T19 | Accepted | Failed | `Mathlib.Data.Int.Basic` does not supply the used `linarith` tactic. |
| T30 | Accepted | Compiled | Model supplied `Mathlib.Tactic`; its new conjunction proof correctly uses h.2 then h.1. |
| T35 | Accepted | Compiled | Model supplied `Mathlib.Tactic.Ring`; the generated integer numerical identity compiled. |

Thus two of these four reported successes depended on the evaluator's added environment. This does not attribute the entire historical-to-pilot change to imports: prompts and generated proofs also changed. In particular original T30 used the reversed components, and original T19 ended with an equality where False was required. The original four saved A responses remain 0/4 after packaging-only extraction correction.

This diagnostic's 2/4 native compilation count is **not** a replacement Round 7 accuracy. The valid original full 40 Qwen4B A result remains historical 1/40 and corrected regrade 3/40.

Evidence: `.morph_cache/continuity_audit_20261218/retired_pilot_native_import_audit.json`. Four raw request/response identities and source hashes are recorded there. No model inference was repeated.

## Actual input lock

`benchmarks/continuity_repair/check_round7_lock.py` passed on:

- All 908 original request records, raw responses and saved sources.
- All 180 D response records and actual request bodies, request keys, raw cache bytes, completed receipts, model digests, initial prompts and historical repair messages.
- Original coverage and all anchored suite/target/result file hashes.
- The 634 C/E/D observations needed for the newly frozen compiler, with 575 nonempty unique compiler inputs.
- The 454 A/B native observations to reuse unchanged.

The retired run's real prompts fail **240** model/arm/case comparisons against the frozen originals. This verifies actual messages rather than trusting its self-declared policy.

Input inventory SHA-256: `90b7cddedc0251641c2cee9404b06810a71dc586e67de7df9088f5e90142f743`.

Receipt: `.morph_cache/continuity_audit_20261218/restored_input_lock.json`.

## Contract corrections and execution tests

Four concrete bypasses were reproduced and fixed:

1. Empty comparison dictionaries passed because missing values compared equal.
2. An empty compiler-fingerprints field suppressed other provenance requirements.
3. Changed prompts/imports/model/runtime were not checked by the claim boundary.
4. Accepted negative controls inside the actual nested turn schema were ignored.

Additional changes preserve frozen arm-specific prompts, reject import injection/stripping in the default continuity mode, inspect exact request identities, and check per-model/arm coverage. The contract now distinguishes metadata checks from verification of actual artifacts and execution.

M3 verification:

- 18 contract tests passed, including 12 new bypass regressions and 6 existing tests.
- 6 actual Lean contract tests then passed with the pinned workspace enabled: correct theorem/name, wrong statement, custom axiom, sorryAx, ambiguous name and import ordering.
- The retired `--full` command was executed and refused before inference.
- The four same-response native-import diagnostics completed without timeout.

The initial broad test discovery skipped the 6 Lean tests because the workspace environment was unset. They were subsequently rerun with the actual isolated workspace and all passed; no skipped test is counted as a pass.

## Incremental experiment

The incremental replay changes only the evaluated compiler snapshot. It reuses the existing 908-record replay and 180-record D extension. Old-generation retries remain historical, so reports must say **first attempt / union of stored attempts**, never fresh pass@2.

The full offline replay **started on 2026-12-18 at approximately 09:09 KST**, after independent review. Root directly observed the live `--full` process (PID 35746, dedicated terminal `vscode:44646:t5`) and atomic progress for **134/634 observations at 09:18:09 KST**: 106 fresh compiler evaluations, 26 verified cache hits and 2 empty-source observations. This is a running checkpoint, not a completed benchmark result.

The final pilot covers the original T01, T19, T30 and T35 for all three models and all three MORPH frontends: **63 saved observations / 60 distinct compiler inputs**. Its final gate-only rerun used **63 cache hits, zero new compilations and zero model calls**. All 63 request/source/response identities and previous-version acceptance values were independently compared with the archived records. A separate read-only review checked all 15 distinct accepted cache entries, including canonical cache bindings, emitted-source hashes, target variants and kernel/exact/clean results.

The final runner's targeted gate reproducer passed two positive controls and rejected 18 individual corruptions. It checks the actual preflight binding for both phases; links the pilot to that exact preflight, frozen input checker and entry/exit runner hashes; rejects unbound legacy cache entries; verifies preserved statements, emitted proof/name, verifier timeouts and bounded local repairs; and reports first-attempt overlap/gain/loss separately from stored-attempt unions. The runtime cache is an explicitly verified symlink outside the frozen compiler sources. Timeouts and infrastructure errors stop execution and save diagnostic evidence.

| Bound artifact | SHA-256 |
|---|---|
| Final runner | `87d465aec40149848ddc95ae3b760edeec694b0ce8b74f9b08b69241af5b9c68` |
| Preflight | `6c80c779ffb16cf84a68ab24fb2caf63224d3fde2ee4c9942101794499821ee3` |
| Completed pilot | `4cd5f6ee7f5f3277f5a57dc7c5f42723d79503feee6885421b347dc79dbdd478` |
| Frozen input checker | `0695f87031d9737e6a42dd42e355928602d4f8c3c9d47a1a1bd0b62327da5798` |
| Compiler source snapshot | `aa684811d63f3450323b30e9ac40b908417512e00e02c87c2f854783d507e6e8` |

Root's exact-artifact review receipt is `round7_current_replay_v2/pilot_review.json` under the audit directory. The reproducer, exact runner copy, original preflight/pilot fixtures and 20-check result receipt are preserved in its `independent_gate_review/` subdirectory.

The full phase retains 634 saved observations (C: 229, E: 225, D: 180), with 575 distinct nonempty compiler inputs. The 60 pilot inputs are reused; only missing current-compiler evaluations are performed. Native A/B and completed old-version evaluations are reused. This experiment measures compiler behavior on the same saved responses. It does not measure a fresh model generation run or a fresh retry policy.

Current progress is in `.morph_cache/continuity_audit_20261218/round7_current_replay_v2/progress.json`; successful completion must produce `full_replay_results.json` after final input, environment and source-hash checks. A running progress file alone is not evidence of completion.

An independent read-only auditor is installed at `benchmarks/continuity_repair/verify_completed_replay.py` (SHA-256 `e79ac7db736636ac3baeddf7f524d6a2c1d812eb3b3aef4ce2dd06bc82a89fd1`). Root ran its `--phase pilot` mode on the actual M3 files: all 63 original observation identities, all 60 cache entries, all accepted flags, frozen source files and every model/arm first-pass/union table passed independent reconstruction. This performed no model or Lean calls. The result is preserved in `round7_current_replay_v2/independent_pilot_result_audit.json`. Full completion must pass the separate `--phase full` audit on the actual 634-record result; that audit is not yet claimed as passed.

The README and benchmark entry-point headers now reflect the completed earlier 908-attempt replay and 120-cell TeX extension, link this recovery record, and retire the changed-protocol run. Historical numerical tables remain preserved.

No commit or push was made. The source tree remains at HEAD `a697d75` with local changes preserved.
