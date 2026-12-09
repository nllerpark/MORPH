# Reproducibility Guide

## 1. Rebuild Lean 4 Metatheory (19 Modules, 40 Jobs)
```bash
lake build Morphed
```

The toolchain is pinned by the top-level `lean-toolchain` file
(`leanprover/lean4:v4.36.0`); elan resolves it automatically.

## 2. Run Full Regression & Adversarial Suite (243 Tests across Rounds 1–8)
```bash
python3 -m unittest discover -s tests -p 'test_*.py' -v
```

Mathlib-dependent tests self-skip when no prebuilt local Mathlib workspace is
discoverable (`MORPH_MATHLIB_DIR` unset and no sibling workspace present);
everything else runs with no LLM server and no network access.

## 2b. Per-Declaration Transitive Axiom Audit
```bash
python3 benchmarks/scripts/audit_axioms.py
```

Audits every top-level theorem/lemma declaration in `src/lean/` via
`#print axioms` under `lake env lean`. Transitive axiom dependencies must be
contained in {`propext`, `Quot.sound`, `Classical.choice`}; `sorryAx`, custom
axioms, `sorry`/`admit`, `unsafe`, and `implemented_by` are rejected.
Regenerate the public table with `--markdown docs/AXIOM_AUDIT.md`.

## 2c. Public CI (Deterministic, No LLM Server)
```bash
# Lean core verification workflow (push/PR to main):
#   .github/workflows/lean-core-verification.yml
#   pinned toolchain build (warnings are failures) -> axiom audit -> full
#   regression suite -> benchmark report consistency check -> deterministic
#   forward/discourse/TeX-proof/reverse/round-trip demos

# Mathlib profile workflow (manual workflow_dispatch only; experimental):
#   .github/workflows/mathlib-profile.yml
#   consumer workspace pinned to Mathlib v4.35.0-rc2
#   (065356127b1dc0016f66b7283ce0ce2c4055aa55) + toolchain v4.35.0-rc2
```

## 3. Run Runnable Quick-Start Examples (A–F)
```bash
./morph verify examples/forward/am_gm_python.py --statement examples/forward/am_gm.tex
./morph verify examples/forward/pythagorean_cert.py --statement examples/forward/pythagorean_cert.tex
./morph verify examples/forward/anaphora_chain.morph
./morph decompile examples/reverse/human_proofs.lean --theorem human_exists_witness --level exposition --format tex
./morph roundtrip examples/bidirectional/linear_chain.lean --theorem chain_bound
./morph document --file examples/project_exposition/mini_project.lean --root-theorem shifted_transitivity --format tex --out /tmp/mini_project.tex
./morph audit-exposition examples/project_exposition/mini_project_generated.tex
./morph sync examples/project_exposition/mini_project_generated.tex --file examples/project_exposition/mini_project.lean
```

## 4. Reproduce Benchmarks & Causal Ablations
```bash
# Benchmark report schema/consistency check + historical-document drift check
python3 benchmarks/scripts/report_benchmarks.py --check

# Frozen Round 7 small-model baseline (3 reference models x 40 problems x 4 arms)
python3 benchmarks/scripts/run_frozen_baseline.py

# Round 4 deterministic compiler ablations (no LLM required)
python3 benchmarks/round4_ablation.py

# Round 5 104-declaration reverse benchmark & ablations (Arms A-E deterministic; Arm F uses optional local Ollama)
python3 benchmarks/round5_benchmark.py

# Optional LLM forward experiments (requires local Ollama with qwen3.5:9b and llama3.1:8b)
python3 benchmarks/controlled_experiment.py
python3 benchmarks/round4_experiment.py
```

## 5. Compile Generated LaTeX to PDF (Optional, requires TeX Live)
```bash
pdflatex -interaction=nonstopmode -output-directory=/tmp benchmarks/round5_artifacts/project_exposition.tex
pdflatex -interaction=nonstopmode -output-directory=/tmp examples/project_exposition/project_exposition.tex
```
