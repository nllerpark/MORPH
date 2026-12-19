# Reproducibility

## Formal Build, Axiom Audit, and Regression Suite

The Lean 4 toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`).
The formal library (`lean_lib Morphed`, `32` modules, `467` audited top-level
`theorem` declarations, `0` `lemma` declarations) and core unit tests do not
require network access or any model service.

```sh
lake build Morphed
python3 scripts/audit_axioms.py
PYTHONPATH=src python3 -m unittest discover -s tests -p 'test_*.py'
```

`scripts/audit_axioms.py` checks every audited top-level `theorem` declaration
(`467` total, `0` `lemma`) across all `32` modules in `src/lean/`, verifies that
transitive axioms are contained in `{propext, Quot.sound, Classical.choice}`,
and rejects `sorryAx`, `sorry`, `admit`, `unsafe`, and `implemented_by`. See
[AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md)
(prior ledgers preserved at [AXIOM_AUDIT.md](AXIOM_AUDIT.md)),
[FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md), and
[FORMAL_PROOF_AND_GAP_LEDGER.md](FORMAL_PROOF_AND_GAP_LEDGER.md).

## Mathlib-Profile Tests (`422/422` Full Suite)

Tests that exercise `lean-mathlib` (such as `tests/test_kernel_replay_integration.py`
and kernel-verified TeX/anonymous-`Since` tests) require a compatible local Mathlib
checkout configured via environment variables:

```sh
PYTHONPATH=src \
MORPH_LEAN_WORKSPACE=/path/to/local/mathlib \
python3 -m unittest discover -s tests -p 'test_*.py' -v
```

With `MORPH_LEAN_WORKSPACE` pointing at the pinned Mathlib checkout (`v4.35.0`,
`56a00585`), the full deterministic suite passes **`422/422`** (`0` failed, `0`
errors, `0` skipped). When no local Mathlib workspace is configured,
Mathlib-dependent tests are explicitly skipped rather than downloading packages.

## Original 40-Problem Continuity & Sealed `+5` Workflow

Start with the [replay completion report](BENCHMARK_REPLAY_COMPLETION_20261218.md),
[continuity audit](BENCHMARK_CONTINUITY_AUDIT.md),
[manifest](../benchmarks/continuity_repair/manifest.json), and
[sealed cumulative +5 design](../benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md).
The original Round 7 corpus (`40` problems, `480` historical cells, `908` saved
attempts + `180` TeX `D` attempts) has **completed** offline same-saved-response
replay (`634` MORPH observations, `0` new LLM calls, independently audited via
`verify_completed_replay.py --phase full` → `ok: true`, `0` regressions). The
sealed cumulative `+5` extension (`T41`–`T45` + `NEG_01`–`03`) under the
identical recovered formal-TeX-statement protocol is also **complete and
independently audited** ([independent_plus5_result_audit.json](../benchmarks/cumulative_40_plus_5_design/independent_plus5_result_audit.json)).
Separate NL-only diagnostics (`post_v080_calibrated_5_version_native`) are never
pooled with formal-statement `40+5`. The v6 run (`60/228`) and changed-protocol
`fair_3way_round7_v1` (`53/240`) are retired and excluded from longitudinal
comparisons. V4 is an archived target-supplied proof-generation experiment.

## Archived Local Model Benchmark & Public Reproducibility Package

See [docs/BENCHMARKS.md](BENCHMARKS.md), [benchmarks/README.md](../benchmarks/README.md),
and [benchmarks/reproducibility/manifest.json](../benchmarks/reproducibility/manifest.json).
To verify all `18` public reproducibility artifacts (original vs. sanitized SHA-256
digests, zero local-path/privacy leaks, and rerun aggregate counts/exact McNemar
`p`-values) and run the deterministic theory-ablation checks:

```sh
python3 benchmarks/verify_reproducibility.py
python3 benchmarks/run_theory_ablations.py --dag-only
```

The following commands reproduce the archived V2 protocol and launch new model
requests; they are not the active saved-response workflow above. The V2 candidate
fingerprint is `0a0caeea439da469cdc4feda09aaa1f859814af68c6687405f0ce7b7a5025070`
in [its results](../benchmarks/expanded_local_v2/results.json).

To reproduce that locked `240`-case general mathematics pre-release benchmark
(`benchmarks/expanded_local_v2/lock.json`, `288` single-pass local Ollama
requests on the predeclared `48`-case stratified probe + `240` native Lean
references):

```sh
python3 benchmarks/run_general_local.py generate /path/outside/repo/model-responses.jsonl
python3 benchmarks/run_general_local.py evaluate \
  /path/outside/repo/model-responses.jsonl \
  /path/to/a697d75 \
  /path/to/local/mathlib \
  /tmp/general_results.json
```

The legacy pilot/targeted-suite runner (`benchmarks/run_local.py`) enforces:
- Loopback-only local Ollama (`127.0.0.1:11434`); cloud/remote tags are rejected.
- Exact SHA-256 model digest verification against `benchmarks/models.json`; models
  are never pulled automatically.
- Frozen suite, manifest, runner, and `docs/MORPH_SOURCE_SPEC.md` SHA-256 lock
  verification before any inference starts.
- Separate reporting of common-support vs. full-suite denominators, unsupported
  vs. unprobed cases, and proof replay vs. synthesis.
