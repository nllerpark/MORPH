# MORPH

MORPH is a research compiler and deterministic decompiler for mathematical
statements and proof sketches. Its forward pipeline accepts a restricted Python
proof DSL, controlled mathematical discourse, and a mathematical TeX proof
subset, then emits Lean 4 for kernel checking. Its reverse pipeline inspects
verified Lean 4 declarations, decodes expressions and proof terms into shared
typed IR, checks closed dependent `Nat`/`Fin`/`Pi` wire certificates in Lean,
and reconstructs controlled discourse, LaTeX, and Markdown exposition with
optional isolated kernel replay.

The supported language fragments are intentionally limited. Parsing, decoding,
or successful elaboration alone does not certify equivalence or a proof. MORPH
keeps unsupported constructs opaque, retains explicit certification hazards
until discharged by kernel replay, and reports every certification stage
separately. See [the supported fragment and trust boundary](docs/SUPPORTED_FRAGMENT.md).

## Release Delta (`v0.7.0` / `2b07517` → `v0.8.0`)

Each row below specifies its **exact dataset** and whether the measured change
is a **compiler/theory effect** (identical fixed inputs, `0` LLM variance) or a
**prompt/spec documentation effect** (local LLM generation under updated
`docs/MORPH_SOURCE_SPEC.md`):

| Dimension | Dataset / Scope | `v0.7.0` (`2b07517`) | `v0.8.0` | Causal Attribution |
|---|---|---:|---:|---|
| Lean 4 formal library | `lean_lib Morphed` (`src/lean/`) | `19` modules | **`23` modules, `318` `theorem` decls** (`0` `sorry`, `0` custom axioms) | Formal theory addition |
| Dependent `Nat`/`Fin`/`Pi` wire cert | Internally frozen v1 (`6` valid / `6` neg) & v2 (`4` valid / `3` neg) | `0 / 6` valid (`0 / 6` neg checked) | **`4 / 6` valid, `6 / 6` neg rejected** (v2: **`4 / 4` valid, `3 / 3` neg rejected**) | **Compiler/theory effect** (`MorphSerializedWire.lean`) |
| Exposition compression | Internally frozen Family B (`8` multi-step derivations) | `29` uncompressed steps | **`10` compressed steps (`-65.5%`)** | **Compiler/theory effect** (`enable_compression`) |
| Bounded DAG sharing | Internally frozen scaling (`d = 4..20`; v2 `d = 24`) | `0 / 5` (no DAG extractor) | **`5 / 5`** (`3 / 5` at default depth `16`; up to **`-17.9%`** bytes vs. unshared at `d = 24`) | **Compiler/theory effect** (`kernel_certificate.py`, `lean_environment.py`) |
| Deterministic verification suite | `tests/test_*.py` (`0` LLM calls) | — | **`353 / 353`** passed (`0` failures/errors/skips) | Deterministic regression check |
| Local LLM `morph_python` | Targeted `14` common-support cases × `3` models (`n = 42`)* | `12 / 42` (`28.6%` pre-spec-fix) | **`25 / 42` (`59.5%`)** | **Prompt/spec documentation effect** (`MORPH_SOURCE_SPEC.md`) |
| Local LLM `morph_discourse` | Targeted `14` common-support cases × `3` models (`n = 42`)* | `18 / 42` (`42.9%` pre-spec-fix) | **`21 / 42` (`50.0%`)** | **Prompt/spec documentation effect** (`MORPH_SOURCE_SPEC.md`) |
| Local LLM `morph_tex` (control) | Targeted `14` common-support cases × `3` models (`n = 42`)* | `8 / 42` (`19.0%`) | `8 / 42` (`19.0%`, unchanged control) | Unchanged control (`0` gained / `0` lost) |

\* Common-support denominator (`14` cases × `3` models = `42`) from the
internally frozen 140-case suite (`externally_sourced_unestablished_independence`,
not claimed as independent held-out). Full-suite conservative lower bounds,
per-model scores, historical exact reproductions (`0` regression), and
limitations are detailed in [docs/BENCHMARKS.md](docs/BENCHMARKS.md).

## Documentation

- [Theoretical Foundations](docs/THEORETICAL_FOUNDATIONS.md) — Curry–Howard–Lambek semantics, attribute grammars/DRT, information/representation complexity, compression, bidirectional semantics, exact certificates, dependent `Nat`/`Fin`/`Pi` core, foundational references, and open obligations.
- [Architecture](docs/ARCHITECTURE.md) — Forward compiler, reverse decompiler, bounded DAG sharing, trust boundaries, and profiles.
- [Formal Verification & Theorem Inventory](docs/FORMAL_VERIFICATION.md) — All `23` Lean 4 modules and `318` verified top-level `theorem` declarations (`0` `lemma`, `0` `sorry`, `0` custom axioms) plus [AXIOM_AUDIT.md](docs/AXIOM_AUDIT.md).
- [Benchmarks & Ablations](docs/BENCHMARKS.md) — Deterministic verification (`353/353`), internally frozen theory-sensitive ablations, historical exact reproductions, and targeted local LLM results with full SHA-256 digests, provenance, and limitations.
- [Source Language Specification](docs/MORPH_SOURCE_SPEC.md) and [Supported Fragment](docs/SUPPORTED_FRAGMENT.md).
- [Installation](docs/installation.md), [Quick Start](docs/quickstart.md), and [Reproducibility](docs/reproducibility.md).

## Build and Verify

Requirements: the Lean 4 toolchain pinned in `lean-toolchain`
(`leanprover/lean4:v4.36.0`) and Python 3.11 or later. Mathlib-profile features
require a compatible local Mathlib checkout configured via `MORPH_MATHLIB_DIR`
(no network downloads or hosted model calls).

```sh
lake build Morphed
python3 scripts/audit_axioms.py
python3 -m unittest discover -s tests -p 'test_*.py'
```

Runnable forward example (`examples/forward`):

```sh
./morph verify examples/forward/pythagorean_cert.py \
  --statement examples/forward/pythagorean_cert.tex
```

## Benchmarks and AI Disclosure

- **Development AI tools**: External and agentic AI coding assistants were used
  during software engineering, formal proof authoring, and documentation
  drafting. They are never proof authorities: every accepted Lean declaration
  is verified by the Lean 4 kernel (`scripts/audit_axioms.py`, `318/318`
  top-level `theorem` declarations, axioms `⊆ {propext, Classical.choice, Quot.sound}`).
- **Local-only evaluation subjects**: All model-assisted benchmark runs are
  strictly restricted to **locally installed Ollama models** on loopback
  (`127.0.0.1`). `benchmarks/run_local.py` rejects cloud/remote tags, checks
  full SHA-256 model digests against `benchmarks/models.json`, never pulls
  models, and requires frozen input locks. Kernel proof replay is explicitly
  distinguished from independent proof synthesis.

## Project Status

MORPH is research software, not a general-purpose theorem prover or unrestricted
translator. Its Lean 4 metatheory (`23` modules, `318` top-level `theorem`
declarations) covers explicitly specified formal fragments; it does not
establish a universal end-to-end refinement theorem for all Python parser,
decoder, or emitter code. Known boundaries and open obligations are documented
in [docs/THEORETICAL_FOUNDATIONS.md](docs/THEORETICAL_FOUNDATIONS.md) and
[docs/SUPPORTED_FRAGMENT.md](docs/SUPPORTED_FRAGMENT.md).

## License

BSD 3-Clause. See [LICENSE](LICENSE).
