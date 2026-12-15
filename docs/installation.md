# Installation

## Requirements

- Python 3.11 or newer.
- The Lean toolchain pinned in `lean-toolchain`, installed through `elan`.
- A compatible local Mathlib environment for Mathlib-profile features.
- Ollama is optional and is used only by the explicitly invoked local model
  benchmark.

No hosted inference service is used by MORPH's compiler or official benchmark.
The benchmark runner checks installed model digests and does not download models.

## Build and test

```sh
lake build Morphed
python3 -m unittest discover -s tests -p 'test_*.py'
```

See [quick start](quickstart.md) and [reproducibility](reproducibility.md).
