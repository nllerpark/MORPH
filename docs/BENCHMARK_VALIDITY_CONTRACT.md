# MORPH benchmark validity contract

## Binding scope: continue the original experiment

The owner's requirement is a continuation of the frozen Round 7 benchmark with separately identified MORPH extensions. Passing a newly invented validator does not authorize changing that requirement.

The reference consists of the original **T01–T40**, original per-arm prompts and recorded requests, pinned model digests, and original inference budgets. Direct Lean must supply its own complete declaration, type, proof, and imports. Do not inject Mathlib, delete authored imports, provide the private Lean proposition, or wrap a bare proof into an expected theorem.

Arm-specific instructions must remain exactly as frozen. Replacing all user prompts with a supposedly symmetric common string changes the experiment. A genuinely new protocol can be studied separately, but cannot replace the longitudinal reference.

The current authorized recovery is **offline replay of saved responses**. It makes zero new model calls. Historical observations, corrected extraction regrades, compiler comparisons, and fresh feedback experiments must remain distinct.

## 1. When a benchmark becomes invalid or its claim becomes limited

| # | Failure condition | Consequence and required treatment |
|---|---|---|
| 1 | Private Lean targets, completed signatures, proofs, or bare-proof wrapping reach a model | Invalid generation comparison. Stop that protocol and preserve the offending request. A private post-generation statement checker is permitted. |
| 2 | The evaluator preloads libraries, strips imports, or repairs Direct Lean code | Breaks Round 7 continuity. Compile the model's full source with its own imports before any private statement audit. Invalid imports are model failures, not a reason to rescue the source. |
| 3 | Hinted and unhinted arms are pooled | Incomparable claim. Arm B's fixed Lean hints and any mathematical-hint MORPH experiment must be labeled and reported separately. |
| 4 | A valid code fence is rejected by extraction | Harness error. Regrade the same raw response with only packaging corrected; preserve the historical score and disclose the correction. Round 7 Qwen4B used `lean4` in 72/79 A and 74/80 B responses. |
| 5 | Kernel success is reported without matching the intended proposition | Incorrect success criterion. Require a private statement check and axiom audit. The newer definitional-equivalence audit is stricter than the historical assignment check and must be identified as regrading. |
| 6 | Compiler-internal repairs are counted as model retries, or hidden | Misleading budget comparison. Record two deterministic MORPH local repairs separately from the one allowed model repair. |
| 7 | Retry feedback loses actual source information or changes between compared conditions | Feedback experiment changes. Preserve the exact prior response and feedback request; compare changed feedback in its own ablation. Do not infer feedback efficacy from compiler replay. |
| 8 | Warnings, synthetic locations, secondary errors, or private checker types enter repair feedback | Harness defect. Filter non-actionable warnings and private checker output; retain real source-level causes and locations. |
| 9 | A model emits unsupported or ambiguous proof grammar | A genuine product/model limitation. Keep the failure in the denominator. General parser changes require semantic and negative tests; do not silently reinterpret ambiguous proof steps to rescue a case. |
| 10 | Compiler, checker, helper, model, or runtime drifts | Invalid paired comparison. Verify actual file hashes and the actual Lean/Mathlib environment before and after execution. A manifest declaration alone is insufficient. |
| 11 | Fixed seed is treated as an identical request | Invalid causal argument. Seed 42 does not equate different prompts, models, backends, or versions. Preserve the complete request identity. |
| 12 | Cached responses or evaluations are reused under a different identity | Invalid evidence. Bind raw response bytes to request/receipt hashes and compiler evaluations to source, statement, checker, version, environment, and policy. Missing metadata must fail closed. |
| 13 | Stored historical retries are presented as retries generated under the current compiler | Invalid end-to-end claim. Report first attempt and the union of saved attempts; never call the latter fresh pass@2. |
| 14 | Timeout, missing toolchain, interrupted evaluation, or an unresolved request is treated as an ordinary proof failure | Infrastructure problem requiring analysis. Checkpoint and stop the affected run. Never silently resend an uncertain request. |
| 15 | Easy cases replace the original suite, cases are selected after outcomes, or overlap is denied | Biased or incomparable benchmark. Retain the original 40; report overlap and non-overlap explicitly. A small smoke is a diagnostic. |
| 16 | Missing records or logs are reconstructed and presented as originals | Invalid provenance. Preserve missing/pending status. Round 7 has all 908 saved responses and sources, but 550 referenced ancillary logs were unavailable in the restored archive. |
| 17 | A model/arm/case disappears from the denominator | Inflated score. Verify the full Cartesian coverage, including failed and empty extracted responses. Another model's result cannot fill a missing cell. |
| 18 | A false-control acceptance is ignored, or validation is never actually executed | Invalid validity claim. Check the real nested result schema and explicit negative-control verdicts. Cost and latency claims require their own recorded evidence. |

An ordinary incorrect proof, unsupported syntax, or unfavorable MORPH score is not itself a reason to change the experiment. Protocol defects and infrastructure failures trigger a stop; valid failures remain results.

## 2. Frozen reference and preserved observations

Reference suite SHA-256:

`594dc86e9d73bd53f0921ad162111563314d5d6d95da1e14cb876283132bfff9`

Private statement catalogue SHA-256:

`bebf4a64ca00f2d8475224d98e1256c8f0a6bb177c68e09920d757ddf385cdea`

| Model | Full frozen digest |
|---|---|
| llama3.1:8b | `46e0c10c039e019119339687c3c1757cc81b9da49709a3b3924863ba87ca666e` |
| qwen3.5:9b | `d63f830f28d515fefea546f213fca7a75e9dd5176ef51a6deabc952d1c99a911` |
| qwen3.5:4b | `7f3251fa6878a78a606bcb3c074283306e5ad2ea411a7774a9dd98a4bc7f2d13` |

Sampling remains temperature 0.1, seed 42, 384 output tokens, think false, one model repair, 120-second request limit, and 45 seconds per Lean invocation. The original request did not explicitly send num_ctx; observed effective context was 32768. Do not invent missing historical runtime receipts.

Lean is 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. MORPH uses verification and two local repairs. Direct Lean imports are exactly those the model authored.

| Evidence | Status and permitted use |
|---|---|
| Original Round 7 A/B/C/E: 480 cells, 908 attempts | Frozen historical observations. All original requests, responses and sources remain unchanged. |
| `round7_replay.json`, SHA `fc127ba4211c304979c68ac92db7f8989e6b5c77abc32025a3ccb8adac898b64` | Completed corrected extraction/semantic regrade and same-response compiler comparison. A/B native results can be reused. C/E candidate was 66eb580e…, not the later compiler. |
| `round7_tex_extension_v2/full_results.json`, SHA `de61b4317da59233be0a7d23e0c8e6d4bc767b0edca2e44f9d068ea50fb83912` | Completed pending D-arm extension: 120 cells, 180 saved attempts. D prompts were newly specified because historical D was pending. Its v0.8.0 column is same-response replay, not independently generated old end-to-end performance. Candidate was 4770e5a0…. |
| 12-case hint and 11-case feedback smokes | Diagnostic only. Keep hinted/unhinted and each feedback policy separate. No general improvement is established by a tie or by selected cases. |
| `nl_e2e_v6` | **Retired at 60/228**, not a valid continuation. Changed tasks, imports, repair and evaluation; claimed disjointness also failed. See its RETIRED.json. |
| `fair_3way_round7_v1` | **Retired at 53/240**. Changed prompts, preloaded Mathlib, stripped authored imports and changed feedback. Its own manifest falsely declared direct_added_imports=[]; a pilot log also shows a 60-second audit despite the declared 45. Preserve as an incomplete diagnostic, never as a replacement baseline. |
| `primary_supported_v4`, `partB_matched_v5`, `v5.1` | Preserve diagnostic artifacts. Private target/scaffold or scope changes prevent use as original end-to-end continuity. |
| Other targeted/expanded diagnostic suites | Retain their own scope, prompts and denominators. No cross-suite longitudinal score claims. |

For example, historical Qwen4B A was 1/40 and corrected extraction regrading is 3/40. The original number is preserved; the correction does not represent new model inference. The corresponding B historical/regraded stored-attempt unions are 0/40 and 14/40.

## 3. Executable recovery gates

The generic checks in [benchmark_contract.py](../src/morph/benchmark_contract.py) now reject missing claim/provenance fields, changed protocol identities, default import injection/stripping, nested false-control acceptance, and model/arm denominator loss. These checks do not prove that self-reported metadata matches execution.

The historical-specific [check_round7_lock.py](../benchmarks/continuity_repair/check_round7_lock.py) therefore verifies the actual evidence:

- Anchored bytes of the original suite, target catalogue, rows, cells, provenance, summary and completed result files.
- Every original request plus all 908 raw responses and saved sources.
- All 180 D request bodies, model digests, request keys, raw response bytes, receipts, initial messages and recorded retry feedback.
- Full original model/arm/case coverage, the unchanged extraction result, 634 C/E/D observations and 575 distinct nonempty compiler inputs.
- The retired run's actual prompts against the original per-arm messages. Its 240 model/arm/case prompt comparisons fail.

The incremental runner must invoke this lock, verify actual toolchain and Mathlib revision, pin the immutable source/checker/helper snapshot, validate cache contents, and enforce its preflight before evaluation. A report that says a gate passed is not a substitute for calling the gate on the executed data.

The retired generation runner refuses both CLI execution and imported phase/preflight entry points before inference. Its original source and results remain preserved.

## 4. Current comparison and reporting rules

Only the new compiler evaluation of the existing C/E/D responses is needed: **634 recorded observations, at most 575 nonempty unique compilations**. Reuse the 454 already evaluated A/B native attempts and all existing old-version observations.

For each model and frontend report the first attempt and stored-attempt union over the original 40, with case IDs for gains, regressions, both-success, only-one-success and neither-success. Show historical scores, evaluator corrections and compiler deltas separately. Preserve every source and request hash.

A feedback formatter change is not measured by this offline compiler comparison. Any later repair-only evaluation must use the original first responses and an explicitly frozen changed feedback policy, reuse exact request-cache hits, and avoid rerunning unchanged first attempts.

No result here authorizes publication, a commit, or a push.
