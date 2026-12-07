# MORPH Round 5 — Reproducibility Guide

Every theorem, unit test, adversarial mutation check, benchmark, ablation, and generated TeX/Markdown artifact in Round 5 can be reproduced from `/Users/ada/opt/MORPH`:

```bash
# 1. Build all 16 Lean 4 metatheory modules (34 Lake jobs, 0 errors, 0 warnings)
lake build Morphed

# 2. Run the complete Round 1–5 regression, linguistics, reverse-compiler & adversarial test suite (80 tests)
python3 -m unittest discover -s tests -p 'test_*.py' -v

# 3. Run the 104-declaration Round 5 reverse-compilation benchmark, causal ablations, Level 6 doc & Arm F comparison
python3 benchmarks/round5_benchmark.py

# 4. Decompile a real prebuilt Mathlib theorem to LaTeX (zero LLM)
./morph decompile --profile lean-mathlib --module Mathlib.Algebra.Order.Ring.Basic --theorem sq_nonneg --level audit --format tex

# 5. Generate a Level 6 project document from any external Lean file
./morph document --file path/to/file.lean --format tex --out out.tex

# 6. Audit and synchronize a generated exposition against Lean truth
./morph audit-exposition benchmarks/round5_artifacts/project_exposition.tex
./morph sync generated.tex --file path/to/file.lean
```

### Preserved Artifacts & Baselines
- Frozen Round 4 baseline: `research/state/ROUND4_BASELINE.json` (163 files, SHA-256)
- Frozen Round 3 baseline: `research/state/ROUND3_BASELINE.json` (120 files, SHA-256)
- Raw Round 5 104-declaration benchmark: `benchmarks/round5_benchmark_results.json`
- Raw Round 5 ablations: `benchmarks/round5_ablation_results.json`
- Generated Level 6 TeX/Markdown/Manifest artifacts: `benchmarks/round5_artifacts/{project_exposition.tex,project_exposition.md,project_manifest.json}`
