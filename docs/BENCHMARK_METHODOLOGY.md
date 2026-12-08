# MORPH Benchmark Methodology

**Status**: documentation-level methodology. The binding rules live in
`benchmarks/protocol.md`; numeric results live in the auto-generated
`docs/SMALL_MODEL_RESULTS.md`; model identities live in `docs/MODEL_PROVENANCE.md`
and `benchmarks/models.json`; the round-by-round record lives in
`docs/BENCHMARK_HISTORY.md`.

## 1. Research question

Whether reusable mathematical compiler infrastructure lets a **small,
general-purpose, off-the-shelf local** language model (without MORPH-specific
fine-tuning) perform substantially more verified formal mathematics — not
whether a large model can write Lean.

Consequently:

- The development agent model is never a benchmark subject.
- Reference subjects are permanent small models (`llama3.1:8b`, `qwen3.5:9b`).
- Large models (including the currently resident `qwen4:35b-a3b-mlx-bf16`)
  are supplementary and never replace the reference suite.
- The deterministic compiler and the Lean kernel are measured/adjudicated
  separately and never mixed with autonomous model success.

## 2. Suites

| Suite | Directory | Purpose | Comparability |
|---|---|---|---|
| A — frozen longitudinal | `benchmarks/frozen/` | Compiler improvement across MORPH versions | Longitudinal (frozen problems/prompts/controls/criteria) |
| B — expanding coverage | `benchmarks/development/` | New mathematical domains as capability expands | Coverage evidence only |
| C — independent held-out | `benchmarks/heldout/` | Generalization to unseen problems | Independent only with pre-frozen compiler + fresh set |

Rules that make the suites meaningful:

1. **Freeze discipline (A)**: problems, prompts, controls, and verification
   criteria are immutable per suite version; any change produces a new version.
2. **No development leakage (C)**: held-out problems are never used for prompt
   tuning or lowering-rule debugging; the compiler is frozen (commit SHA)
   before evaluation; post-hoc rule fixes require a new set and a new run.
3. **Honest denominators**: failed and unsupported examples stay in the
   denominator; unsupported is reported as unsupported, never excluded.
4. **Preserved raw evidence**: exact prompts, problem IDs, model configuration,
   raw responses, generated source, Lean source, diagnostics, kernel/certification
   receipts, axiom audits, token counts, timings, seeds, and compiler commit SHA
   are retained for every experiment.

## 3. Arms (per reference model, Suite A v1)

A. Direct Lean generation.
B. Direct Lean + comparable theorem retrieval and diagnostic assistance.
C. MORPH Python frontend.
D. MORPH TeX frontend. *(pending: Round 7 M5)*
E. MORPH mathematical discourse frontend.
F. Combined MORPH frontends. *(pending: requires D)*

Separate, never mixed in: deterministic compiler benchmark (regression suite,
round-trip verification) and reverse-compilation benchmark (zero-LLM).

## 4. Fairness controls

Identical across arms and models within a run: problem set and order; model
identity and quantization (digest-recorded); sampling (temperature 0.1, seed
42, `num_predict` 384, `think:false` with renderer fallback); output budget;
repair budget (1); compile timeout (45 s); request timeout (120 s); retrieval
resources (arm B: frozen per-problem hint; no arm receives hidden reference
proofs); leak guard (no Lean tactic names, Mathlib names, or internal names in
any prompt).

## 5. Verification and certification criteria

- **Kernel acceptance**: `lake env lean --stdin` in the Mathlib workspace.
- **Axiom audit**: `#print axioms` report required; forbidden source tokens
  (`sorry`, `admit`, custom `axiom`) forbidden; axiom set ⊆ {`propext`,
  `Classical.choice`, `Quot.sound`}; `sorryAx` or anything else ⇒ failure.
- **Statement preservation**: MORPH arms carry an independent kernel-checked
  statement-equivalence certificate (frozen TeX vs generated Lean). A proof of
  a modified theorem is a failure.
- **Disclosed asymmetry**: direct arms (A/B) state their own theorems, so no
  independent statement certificate is possible; `certified_statement` is
  reported False for them (historical fact: 0/N). This is a property of the
  protocol, not of model quality.
- **First pass** = verified on repair turn 0; **certified** = verified +
  independent statement certificate. Kernel acceptance and independently
  certified success are always reported separately.
- Exact theorem retrieval is always distinguished from new proof construction.

## 6. Reporting methodology

- Headline numbers are **generated**, never hand-maintained:
  `benchmarks/scripts/report_benchmarks.py` reads machine-readable records,
  validates schemas, recomputes aggregates from raw rows, checks every
  historical documented claim against raw data (drift detection), and
  regenerates `docs/SMALL_MODEL_RESULTS.md`, `benchmarks/plots/*.svg`, and the
  README auto-generated section.
- `--check` mode exits non-zero on any schema or consistency failure.
- Historical (Rounds 2–6) and longitudinal (Suite v1) results are structurally
  separated everywhere; cross-round comparisons must disclose model,
  quantization, and set changes.
- Unfavorable and inconclusive results are always included (e.g. Round 4 arm G's
  uncertified slips, Round 5 arm F's 0/12 certified narrative baseline, Round 6's
  overlapping confidence intervals at N=10).

## 7. Known limitations (disclosed, not hidden)

1. Historical rounds used different sets, models, quantizations, and budgets;
   only within-round arm comparisons are valid for them.
2. Round 6's subject (`qwen4:35b-a3b-nvfp4`) is uninstalled; those results are
   unreproducible on this machine without a re-pull.
3. N=10 (Round 6) and N=8 (Round 2) pilots cannot support statistical
   superiority claims; confidence intervals overlap.
4. Wall-clock values in Rounds 4–6 include GPU contention from concurrent jobs
   (recorded via `astop`); correctness metrics are unaffected.
5. No human-subject evaluation has ever been conducted; structural and PRISM
   metrics do not establish measured human comprehension.
6. No 1B–2B reference model is installed; the small-model reference suite
   currently covers 7B–9B (both references) and 3B–4B (one unused model).
7. Suite-v1 arms D/F cannot run until the TeX proof frontend exists; they are
   reported as blockers.
8. Effective context must be re-measured via `/api/ps` at every run; configured
   windows (e.g. 1,048,576) are not evidence of usable context.
