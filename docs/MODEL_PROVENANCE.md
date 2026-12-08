# MORPH Model Provenance Record

**Status**: binding record per the Permanent Small-Model Benchmark Policy (Round 7).
Machine-readable source of truth: `benchmarks/models.json`. Digests measured
2026-12-08 via `shasum -a 256` over
`~/.ollama/models/manifests/registry.ollama.ai/library/<family>/<tag>` (manifest
digest = model digest; config digest read from the manifest JSON).

## 1. Role separation (policy section 1)

| Role | Instance | Benchmark subject? |
|---|---|---|
| Development agent model | The large model developing MORPH in the agent session | **No** |
| Benchmark inference models | Small general-purpose local models below | Yes (reference suite) |
| Deterministic compiler | MORPH (zero LLM in forward/reverse paths) | Measured separately |
| Verification backend | Lean 4.36.0 kernel + `#print axioms` audit | Adjudicator only |

The central research question is whether compiler infrastructure improves
**small, general-purpose, off-the-shelf local** models (without MORPH-specific
fine-tuning). Large-model results are supplementary and never replace the
reference suite.

## 2. Reference models (permanent)

### `llama3.1:8b`
| Field | Value |
|---|---|
| Model digest | `sha256:46e0c10c039e019119339687c3c1757cc81b9da49709a3b3924863ba87ca666e` |
| Config digest | `sha256:455f34728c9b5dd3376378bfb809ee166c145b0b4c1f1a6feca069055066ef9a` |
| Architecture / params | `llama` / 8.0B total, no active-param notion |
| Quantization | Q4_K_M |
| Disk size | 4.9 GB (`ollama list`, 2026-12-08) |
| Declared context | 131,072 |
| Backend | Ollama local |
| Sampling used | R2: temp 0.1, **no seed**, num_predict 512, max repairs 2 · R3: temp 0.1, seed 42, num_predict 384, max repairs 1 · R4: temp 0.1, seed 42, num_predict 320, max repairs 1 |
| Rounds as subject | 2, 3, 4 |

### `qwen3.5:9b`
| Field | Value |
|---|---|
| Model digest | `sha256:d63f830f28d515fefea546f213fca7a75e9dd5176ef51a6deabc952d1c99a911` (2026-12-08 re-pull) |
| Config digest | `sha256:5722a374e0a15d5fb862583dc2866284414447af80a518bd25eba2272695b7cb` |
| Architecture / params | `qwen35` / 9.7B total |
| Quantization | NVFP4 (MLX multi-tensor safetensors, 788 layers, 7,639,445,063 bytes; ollama >= 0.22.0) |
| Disk size | 7.6 GB (`ollama list`, 2026-12-08) |
| Context | configured window 32,768 (`ollama ps`, 2026-12-08); export declares none in manifest |
| Backend | Ollama local, `mlx` runner |
| Sampling used | R3: temp 0.1, seed 42, num_predict 384, max repairs 1 · R4: temp 0.1, seed 42, num_predict 320, max repairs 1, `think:false` · R5 Arm F: temp 0.1, seed 42, num_predict 240, timeout 45 s |
| Rounds as subject | 3, 4, 5 (Arm F only, strictly separated) |

## 3. Available small models (investigation ranges, policy section 2)

| Range | Status | Model | Notes |
|---|---|---|---|
| 1B–2B | **MISSING** | none installed | Only custom project fine-tunes (`evaluator*`, `generator*`, `size-probe`) exist below 3B; excluded (not general-purpose, pre-date MORPH benchmarking). Restoration requires an explicit author tag choice, a network pull, and ~2–15 GB disk. Not pulled automatically: silent substitution is forbidden. |
| 3B–4B | installed | `qwen3.5:4b` (`sha256:7f3251fa6878a78a606bcb3c074283306e5ad2ea411a7774a9dd98a4bc7f2d13`, config `sha256:2dacb491745bc7b2a481550d5b44d5737b0bde4ab1bd8f8d360d33e76a65fd3b`, NVFP4 MLX safetensors 733 layers / 3,973,455,737 bytes, 4.0 GB, 2026-12-08 re-pull) | Parameter count not independently measured. First benchmark subject: Round 7. |
| 7B–9B | installed | both reference models above | — |

## 4. Large models (supplementary only — never reference-suite replacements)

### `qwen4:35b-a3b-nvfp4` — Round 6 subject, **NO LONGER INSTALLED**
- Round 6 raw record: architecture `qwen4_moe`, quantization NVFP4 (per tag),
  `mlx` runner, effective context **131,072** (inspected via `/api/ps` at run
  time; the advertised window was *not* assumed), VRAM resident 52,663,558,136
  bytes, controls temp 0.1 / seed 42 / num_predict 384 / max_repairs 1 /
  `think:false` / timeout 120 s.
- Confirmed uninstalled 2026-12-08 (`ollama list`). Digest not recorded while
  installed. Restoration requires re-pulling the exact tag (network + disk);
  until then its results are historical and unreproducible on this machine.

### `qwen4:35b-a3b-mlx-bf16` — currently resident (2026-12-08)
| Field | Value |
|---|---|
| Model digest | `sha256:f422421aa3b815e142b27ff46c8645093f197b3299d8c02d7260b3738da8b35c` |
| Config digest | `sha256:4f0ea8aabd8f412bb6077c3115b5f46e2e195b25b6047f7ed2327b1611792ad4` |
| Architecture | `qwen4_moe` |
| Parameters | 56.8B total (`ollama show`); tag suggests 35B-total/3B-active; **active count not independently measured** |
| Quantization | BF16 |
| Disk size | 113 GB |
| Declared context | 1,048,576 |
| Resident state | 173 GB, 100% GPU, `mlx` runner, `ollama ps` context 1,048,576 (configured window) |
| Capabilities | completion, vision, tools, thinking (levels false…max, default high) |
| License | Apache 2.0 |
| Used in rounds | none yet; planned Round 7 **supplementary** subject only |

**Effective-context discipline (Round 6 lesson)**: `ollama ps` reports the
configured window, not the measured effective context. Every future run must
re-inspect the effective context via `/api/ps` at run time and keep prompts
within a conservative budget. BF16-vs-NVFP4 subjects are different
quantizations of the same family: Round 6 and Round 7 large-model numbers are
**not** comparable.

### `gemma4:26b`
`sha256:001e5dafc3c77684c2307ebc6ab8e336e10c9b18eca52acf547d72fc83c3ca8c`
(config `sha256:cd16db7156ed565454ebd05c77012323f4df73ab8d80d28519cc3afe57426b89`),
`gemma4`, 25.2B, Q4_K_M, 18 GB, declared context 262,144, renderer
`gemma4-large`. Never used; supplementary only.

### `mistral-small3.2:24b`
`sha256:5a408ab55df5c1b5cf46533c368813b30bf9e4d8fc39263bf2a3338cfa3b895b`
(config `sha256:7ae301728ba8f217be575419ca950190a4d43cfa293ffa9732ce6eb6498d7f6d`),
15 GB. Outside the small ranges; never used; not a reference model.

## 5. Excluded model families

- **Custom merged/fine-tuned** (`evaluator-merged`, `generator-merged`,
  `evaluator`, `evaluator-base`, `generator`, `generator-base`, `size-probe`):
  not general-purpose language models; provenance predates MORPH benchmarking.
- **Cloud models** (`mistral-large-4:cloud`, `muse-spark-open:cloud`,
  `beam:cloud`, `minimax-m3.1-flash:cloud`, `glm-5.3:cloud`, `minimax-m3:cloud`,
  `glm-5.2:cloud`, `kimi-k3:cloud`, `kimi-k2.7-code:cloud`): quantization,
  backend, and effective context are not locally controllable or inspectable;
  incompatible with the fairness controls (policy section 5).
- **`nomic-embed-text`**: embedding model, not a generative subject.

## 6. Host environment (measured 2026-12-08)

| Field | Value |
|---|---|
| CPU | Apple M3 Ultra |
| RAM | 274,877,906,944 bytes (256 GiB), `sysctl hw.memsize` |
| OS | macOS 27.2.1 arm64, `sw_vers` |
| Python (Round 6 record) | 3.15.2 |
| Lean | 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, arm64-apple-darwin |
| Disk free | 385 GiB (`df -h /`, 2026-12-08) |
| Inference server | Ollama local (default runner `mlx`) |

## 7. Substitution rules

1. Never silently substitute a different model, quantization, or backend for a
   recorded subject; any change starts a new record and breaks longitudinal
   comparability with the old one.
2. Every run records: exact tag, model digest, quantization, effective context
   (measured), backend, sampling configuration, and compiler commit SHA.
3. Model weights are never committed to the repository.

## 8. 2026-12-08 same-tag re-pull repair (`qwen3.5:9b`, `qwen3.5:4b`)

The GGUF exports pulled 2026-07-07 (9b) / 2026-07-10 (4b) failed to load under
Ollama 0.40.21 (`qwen35.rope.dimension_sections` array-length error); see
`benchmarks/results/round07/baseline/INFRASTRUCTURE_BLOCKER_qwen35_load.md`.
The author approved a same-tag re-pull (option 1). The registry now serves
MLX multi-tensor safetensors exports (NVFP4), so:

- Both tags have new manifest and config digests (sections 2 and 3 above).
- The quantization format changed (Q4_K_M GGUF -> NVFP4 MLX safetensors).
  Per rule 1, **Round 7 `qwen3.5:9b` results are not longitudinally comparable
  with Rounds 3-5 results**; both records are preserved and labeled.
  `qwen3.5:4b` has no prior benchmark history, so no comparability is broken.
- The superseded blobs are preserved on disk
  (`sha256-dec52a44...` 9b, `sha256-81fb60c7...` 4b) and their digests are
  recorded in `benchmarks/models.json` under `superseded_export`.
