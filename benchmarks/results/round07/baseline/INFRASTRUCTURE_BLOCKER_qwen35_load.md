# Infrastructure blocker: qwen3.5:9b / qwen3.5:4b cannot load (found in Round 7 frozen-baseline pilot)

- Discovered: 2026-12-08 (Asia/Seoul), during the frozen small-model baseline pilot
  (astop job `job-python3-3e7ab4b3`).
- Status: **REPAIRED 2026-12-08** — author approved option 1 (same-tag re-pull).
  Both tags re-pulled; new manifests are MLX multi-tensor safetensors (NVFP4):
  `qwen3.5:9b` = `sha256:d63f830f28d515fefea546f213fca7a75e9dd5176ef51a6deabc952d1c99a911`
  (config `sha256:5722a374e0a15d5fb862583dc2866284414447af80a518bd25eba2272695b7cb`,
  788 layers, 7,639,445,063 bytes), `qwen3.5:4b` =
  `sha256:7f3251fa6878a78a606bcb3c074283306e5ad2ea411a7774a9dd98a4bc7f2d13`
  (config `sha256:2dacb491745bc7b2a481550d5b44d5737b0bde4ab1bd8f8d360d33e76a65fd3b`,
  733 layers, 3,973,455,737 bytes). Both load and serve under Ollama 0.40.21
  (mlx runner, configured context 32,768). Old blobs preserved on disk.
  Provenance updated in `benchmarks/models.json` (`superseded_export`) and
  `docs/MODEL_PROVENANCE.md` section 8. Quantization format changed
  (Q4_K_M GGUF -> NVFP4 MLX), so Round 7 qwen3.5:9b results are not
  longitudinally comparable with Rounds 3-5; both records are preserved.

## What happened

1. The pilot ran `llama3.1:8b` to completion (40 cells, real model output), then ran
   every `qwen3.5:9b` and `qwen3.5:4b` cell. Every request to both qwen models
   returned HTTP 500 (model load failure), producing 160 api-error rows.
2. The runner integrity gate correctly FAILED the run (`passed=false`,
   `api_errors=160`, `missing=0`, `unclassified=0`). The run has no `COMPLETED`
   marker and is preserved verbatim at
   `benchmarks/results/round07/baseline/runs/baseline_pilot/`.
3. After the gate, the harness crashed in `summarize()` (KeyError while building the
   paired comparisons). That was a latent harness bug independent of the model
   failure; it is fixed below.

## Root cause

Ollama was upgraded to 0.40.21 on 2026-12-07 (Homebrew symlink updated Dec 7 19:02).
The running server (started 2026-12-08 06:57) uses the new llama.cpp runner, but the
installed qwen3.5 GGUFs were pulled 2026-07-07 (9b) and 2026-07-10 (4b) and fail to
load under it:

```
error: Failed to load mmproj model from .../sha256-dec52a44...
error loading model hyperparameters: key qwen35.rope.dimension_sections
       has wrong array length; expected 4, got 3
```

This is a model-export / runner-format incompatibility introduced by the upgrade.
`llama3.1:8b` (pulled 2026-09-14) is unaffected and loads/serves normally.
No older Ollama binary exists on this machine (Cellar contains only 0.40.21), and
restarting the server would unload the resident 35B development model that serves
the active session, so a server-side fix is not available without authorization.

## Evidence

- `benchmarks/results/round07/baseline/pilot_job.log` (GATE line + traceback)
- `benchmarks/results/round07/baseline/runs/baseline_pilot/gate.json` (160 api-error entries)
- `benchmarks/results/round07/baseline/runs/baseline_pilot/rows.jsonl`
  (qwen rows: `response.error` set, `wall_s` 0.0, empty content)
- Live probes 2026-12-08: identical load error for both tags.

## Registry state (read-only check, 2026-12-08)

ollama.com currently serves UPDATED exports of the same tags (different digests,
plus a separate projector layer):

| Tag | Layer | Registry digest | Bytes |
|---|---|---|---|
| qwen3.5:9b | model | `sha256:02d45dc1cf451ba2475ac33b301c2dd8f985abe4c182ce04a1f2f5bf0260278d` | 5,629,109,120 |
| qwen3.5:9b | projector | `sha256:f836f08f921193f4d6b6a6952dba0a6fb116759d26a757bcb395d570d73976ca` | 921,704,832 |
| qwen3.5:4b | model | `sha256:a9d0a3e1d8c91732a3812becd31f8d4a8ff57414903f226306069f0437e2ac50` | 2,648,593,216 |
| qwen3.5:4b | projector | `sha256:e56a899b1540860385465756dd308c84417410b94dbc1c380adffd20a921ca60` | 675,569,120 |

Local (broken) blobs kept for provenance:

| Tag | Digest | Bytes |
|---|---|---|
| qwen3.5:9b | `sha256:dec52a44569a2a25341c4e4d3fee25846eed4f6f0b936278e3a3c900bb99d37c` | 6,594,462,816 |
| qwen3.5:4b | `sha256:81fb60c7daa80fc1123380b98970b320ae233409f0f71a72ed7b9b0d62f40490` | 3,389,971,840 |

## Repair options

1. **(Recommended) Re-pull the same tags**: `ollama pull qwen3.5:9b` and
   `ollama pull qwen3.5:4b` (~9.8 GB total; 326 GiB free on disk). No server
   restart is required, so the resident 35B and the active session are untouched.
   Model digests change: `benchmarks/models.json` and `docs/MODEL_PROVENANCE.md`
   must be updated, the superseded digests above recorded, and old blobs kept.
   Caveat: this is a download, and the Round 7 instructions hold downloads
   ("Do not download additional models yet"). A same-tag re-pull repairs the
   designated reference suite and adds no model, but it changes experimental
   provenance, so explicit author authorization is required.
2. Run the baseline with `llama3.1:8b` only. This is NOT the frozen suite
   (1 of 3 reference models); it could only ever be reported as an explicitly
   labeled partial smoke run, never as the frozen baseline.
3. Wait for an author-provided compatible export or an Ollama fix.

## Harness fixes committed with this record

- `chat()`: the think-knob fallback now fires only on genuine knob rejections
  (HTTP 400/422, or a response body mentioning `think`). HTTP 500 load failures
  are recorded immediately instead of being retried as knob rejections.
- `probe_model()`: fail-fast availability probe before each model phase (3
  attempts). On failure the run aborts before any cell for that model is written
  (`PROBE_FAILED.json`, rc=2). Verified: detects the broken qwen3.5:9b in ~11 s.
- `summarize()`: fixed a latent KeyError in paired-comparison construction
  (`by_id` was keyed by problem id but looked up by `(model, arm, id)`);
  unit-tested with synthetic cells and the empty-cells path.
- `report_benchmarks.py`: round07 ingestion finished (per-run tables, scaling
  line, chart links, README section); cross-check of runner cells against raw
  rows unit-tested (happy path + mutated-field detection).
