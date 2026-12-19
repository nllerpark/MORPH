# Local MORPH benchmark

## Current Work: Original 40-Problem Continuity

The [recovery record](../docs/BENCHMARK_RECOVERY_20261218.md) tracks the active
compiler-only replay. The [continuity audit](../docs/BENCHMARK_CONTINUITY_AUDIT.md)
and [continuity_repair/manifest.json](continuity_repair/manifest.json) preserve
the original `40` problems, `480` historical cells and `908` saved attempts.
The earlier `v0.8.0` versus frozen `66eb580e…` replay is complete. Historical
Round 7 outcomes remain separate because compiler and evaluator versions differ.

TeX D on the same `40` problems is complete (`120` cells, `180` saved attempts).
The active frozen compiler `aa684811…` replays the existing C/E/D responses;
completed native A/B and old-version evaluations are reused. There are no new
model requests and no final current-accuracy claim while this replay is running.
Existing expansion fixtures are recorded in the
[feature delta inventory](continuity_repair/feature_delta_inventory.json)
with separate denominators. The v6 run was retired at `60/228` records and
`fair_3way_round7_v1` at `53/240` cells. Archived V4 results supplied exact Lean
targets and Mathlib context and allowed bare `by` bodies; they are not
original-suite whole-Lean synthesis results.

## Archived `run_local.py` Protocol: Scope and Status

The legacy `run_local.py` model runner described below is local-only. It contacts a fixed loopback Ollama endpoint,
verifies each requested full digest against local `/api/tags`, rejects
remote/cloud entries, and never downloads a model. It compares Direct Lean,
retrieval-assisted Lean, and the MORPH Python, discourse, and TeX front ends.
Every model-generation arm uses the same temperature, seed, completion-token
ceiling, context ceiling, timeout, and maximum of two passes.

The Lean arms receive the same proposition in Lean syntax and the same list of
preloaded modules. Retrieval-assisted Lean also receives the frozen retrieval
hint. Each MORPH arm receives its own grammar and examples from the source
language guide. The prompts contain no support-probe source.

`pilot_cases_v1.json` is a development-informed pilot adapted from existing
MORPH examples and regression tests. It covers arithmetic, algebra, linear
algebra, analysis, topology, logic, dependent types, and typeclasses/tensors.
It is not an independent or held-out evaluation suite. The runner requires the
explicit `--pilot` flag and verifies the case, model, and runner digests before
inference. A future independent suite must be frozen separately as
`cases_v1.json`; the pilot must not be relabeled as independent.

The model manifest records the exact local tags, full digests, observed
quantization and backend metadata, runtime, host, and sampling budget.
`qwen3.5:9b` was reported as `nvfp4` by `ollama show`, while the local tags API
returned an empty quantization field; this discrepancy is recorded. The
optional Qwen3-Coder-Next tag was not installed and was not downloaded. Hosted
models and APIs are excluded.

## Verification and metrics

Before inference, Lean checks that each target has type `Prop`. A known-good
source probe checks MORPH frontend support when one is available for that target
and frontend. The results report supported, unsupported, unprobed, and preflight
errors. All cases remain in the denominator. Inference runs only for supported
pairs. Supported rows record first and final pass separately, Lean
elaboration and kernel acceptance, axiom audit output, retrieval hint count
and context digest, frontend diagnostics, prompt and completion tokens,
generation and wall time, Lean time, and runner peak RSS. Generated answers and
prompts are not written to results. The actual installed model metadata and
runtime load state are captured from the local Ollama API.

Model-generated proof attempts, MORPH semantic preservation, MORPH proof
reconstruction, kernel replay, and independent synthesis are separate fields.
This runner does not perform reverse proof replay or MORPH-independent
proof synthesis. A passing frontend compile is not counted as independent
synthesis. Certificate rejection metrics require a separate adversarial run
and are reported as not run unless measured.

The runner requires an isolated Mathlib checkout at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` and Lean 4.35.0. It accepts a
standalone Mathlib repository or a consumer workspace only when the Mathlib
package is not a symlink. The model comparison described here is a pilot and does not
establish independent benchmark performance.

## Archived Pilot Reproduction

This command launches new pilot inference; it is not the active saved-response
continuity workflow above. Set `MORPH_LEAN_WORKSPACE` to the isolated pinned Mathlib checkout and run:

```sh
python3 benchmarks/run_local.py --pilot --output benchmarks/results/pilot_results_v1.json
```

Use repeated `--arm` flags to select arms for a partial run. Each row records
the runner digest. The runner atomically saves an incomplete checkpoint with
the suffix `.partial` after each row and removes it once the completed output
has been written. Benchmark scores use only completed runs.

`pilot_frozen_v1.json` locks the suite, model manifest, source guide, and runner. For an
independent evaluation, supply a separately curated suite and its matching
independent lock file; do not reuse the pilot lock. The runner does not accept
a configurable endpoint. Results contain no generated responses, prompts,
local paths, or process logs.
