# MORPH Benchmarks

This directory holds every MORPH benchmark definition, raw experimental record,
and generated report. It implements the **Permanent Small-Model Benchmark Policy**
(Round 7). The central research question: *can reusable mathematical compiler
infrastructure improve the formal mathematical capability of small,
general-purpose language models without additional training?*

## Structure

```
benchmarks/
  README.md            this file
  models.json          machine-readable model provenance (digests, quantization, context, sampling)
  protocol.md          benchmark protocol: suites, arms, fairness controls, certification criteria
  frozen/              Suite A — frozen longitudinal reference benchmark (v1: 40 problems, 6 arms)
  development/         Suite B — expanding mathematical coverage (development-time problems)
  heldout/             Suite C — independent held-out evaluation (frozen-compiler protocol)
  results/             per-round indices of raw artifacts (round02 .. round07)
  plots/               generated SVG charts (never hand-edited)
  scripts/             freeze + reporting tooling
  *.json               historical raw result files (rounds 2-6), preserved in place
  round6_pilot_artifacts/  raw model outputs + Lean error logs (Round 6)
```

## Adaptation note (policy section 7)

Historical raw artifacts (Round 2–6 result JSONs, Round 6 raw outputs) remain
at their original paths because Rounds 1–5 documentation cites them verbatim
(`docs/DOCUMENTATION_INDEX.md`, section 5: "preserved verbatim ... for manifest
and link integrity"). `results/roundNN/manifest.json` indexes those canonical
paths machine-readably instead of duplicating or moving them. No historical
artifact has been deleted, renamed, or modified.

## Reporting

`scripts/report_benchmarks.py` is the single source of headline numbers:

```
python3 benchmarks/scripts/report_benchmarks.py           # regenerate tables, SVGs, README section
python3 benchmarks/scripts/report_benchmarks.py --check   # validate + consistency check only (exit 1 on drift)
```

It reads only machine-readable records (`models.json`, `frozen/`, `results/`,
raw result JSONs), validates schemas, recomputes aggregates from raw rows,
detects drift between historical documents and raw records, and regenerates
`docs/SMALL_MODEL_RESULTS.md`, `benchmarks/plots/*.svg`, and the README
benchmark section between the auto-generated markers. Headline numbers are
never maintained by hand.

## Model policy (summary)

- Development agent models are **not** benchmark subjects.
- Reference models: `llama3.1:8b`, `qwen3.5:9b` (7B–9B range). `qwen3.5:4b`
  covers 3B–4B. No 1B–2B model is installed (see `models.json`,
  `missing_reference_models`); restoring one requires an explicit tag choice
  and a network pull.
- Large models are supplementary only and never replace the reference suite.
- Exact tags, digests, quantizations, contexts, backends, and sampling
  configurations are recorded in `models.json`. Silent substitution of models
  or quantizations is forbidden.
