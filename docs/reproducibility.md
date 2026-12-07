# Reproducibility Guide

## 1. Rebuild Lean 4 Metatheory (16 Modules, 34 Jobs)
```bash
lake build Morphed
```

## 2. Run Full Regression & Adversarial Suite (80 Tests across Rounds 1–5)
```bash
python3 -m unittest discover -s tests -p 'test_*.py' -v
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
