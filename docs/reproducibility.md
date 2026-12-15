# Reproducibility

## Formal Build, Axiom Audit, and Regression Suite

The Lean 4 toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.36.0`).
The formal library (`lean_lib Morphed`, `23` modules, `318` top-level `theorem`
declarations, `0` `lemma` declarations) and core unit tests do not require
network access or any model service.

```sh
lake build Morphed
python3 scripts/audit_axioms.py
python3 -m unittest discover -s tests -p 'test_*.py'
```

`scripts/audit_axioms.py` checks every top-level `theorem` declaration (`318`
total, `0` `lemma`) across all `23` modules in `src/lean/`, verifies that
transitive axioms are contained in `{propext, Quot.sound, Classical.choice}`,
and rejects `sorryAx`, `sorry`, `admit`, `unsafe`, and `implemented_by`. See
[AXIOM_AUDIT.md](AXIOM_AUDIT.md) and
[FORMAL_VERIFICATION.md](FORMAL_VERIFICATION.md).

## Mathlib-Profile Tests

Tests that exercise `lean-mathlib` (such as `tests/test_kernel_replay_integration.py`)
require a compatible local Mathlib checkout configured via environment variables:

```sh
MORPH_LEAN_WORKSPACE=/path/to/local/mathlib \
MORPH_MATHLIB_DIR=/path/to/local/mathlib \
python3 -m unittest tests/test_kernel_replay_integration.py -v
```

When no local Mathlib workspace is configured, Mathlib-dependent tests are
explicitly skipped rather than downloading packages.

## Local Model Benchmark & Public Reproducibility Package

See [docs/BENCHMARKS.md](BENCHMARKS.md), [benchmarks/README.md](../benchmarks/README.md),
and [benchmarks/reproducibility/manifest.json](../benchmarks/reproducibility/manifest.json).
To verify all `18` public reproducibility artifacts (original vs. sanitized SHA-256
digests, zero local-path/privacy leaks, and rerun aggregate counts/exact McNemar
`p`-values) and run the deterministic theory-ablation checks:

```sh
python3 benchmarks/verify_reproducibility.py
python3 benchmarks/run_theory_ablations.py --dag-only
```

The benchmark runner (`benchmarks/run_local.py`) enforces:
- Loopback-only local Ollama (`127.0.0.1:11434`); cloud/remote tags are rejected.
- Exact SHA-256 model digest verification against `benchmarks/models.json`; models
  are never pulled automatically.
- Frozen suite, manifest, runner, and `docs/MORPH_SOURCE_SPEC.md` SHA-256 lock
  verification before any inference starts.
- Separate reporting of common-support vs. full-suite denominators, unsupported
  vs. unprobed cases, and proof replay vs. synthesis.
