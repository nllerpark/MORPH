# Installation & Environment Setup

MORPH requires zero third-party Python packages for deterministic forward compilation, reverse compilation, and mathematical exposition.

## 1. Prerequisites
- **Python**: 3.11 or newer (verified on Python `3.14.2`, standard library only).
- **Lean 4 & Lake**: Installed via [elan](https://github.com/leanprover/elan). Standalone `lean-core` profile uses Lean `v4.36.0` (configured in `lakefile.lean`).
- **Prebuilt Mathlib Workspace (optional, for `--profile lean-mathlib`)**: Reuses an existing compatible local Mathlib project without downloading or rebuilding Mathlib (verified with `leanprover/lean4:v4.35.0-rc2` and Mathlib commit `06535612`). Point MORPH to it via:
  ```bash
  export MORPH_MATHLIB_DIR=/path/to/your/mathlib-workspace
  ```
- **LaTeX (optional)**: TeX Live (`pdflatex` / `xelatex`) if you wish to compile generated `.tex` expositions into PDFs.
- **Ollama (optional)**: Only required if running the optional LLM benchmark scripts (`benchmarks/controlled_experiment.py`, `benchmarks/round4_experiment.py`, or Arm F of `benchmarks/round5_benchmark.py`). Deterministic forward compilation, reverse decompilation, and TeX generation require **no LLM**.

## 2. Build & Verify Installation
```bash
# 1. Clone private repository and enter workspace
git clone <private-repo-url> MORPH
cd MORPH

# 2. Build all 16 Lean 4 metatheory modules (34 Lake jobs)
lake build Morphed

# 3. Verify CLI executable
./morph --help

# 4. Run the full Round 1–5 regression & adversarial test suite (80 tests)
python3 -m unittest discover -s tests -p 'test_*.py' -v
```
