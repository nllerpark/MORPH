# MORPH Public Research Preview — Release Metadata & Publication Record

**Milestone**: `v0.6.0` Public Research Preview
**Author**: Park Junhu
**Sole release target**: `nllerpark/MORPH`
**Baseline commit**: `869ec68` (Round 7 frozen small-model baseline, complete)
**Repository**: https://github.com/nllerpark/MORPH

> This repository is an **independent** mathematical compiler research project.
> It is **not** a companion, supplement, or satellite of any Riemann Hypothesis
> (RH) or Generalized Riemann Hypothesis (GRH) manuscript, and carries no
> RH/GRH promotional framing. Any GRH/Yang–Mills mentions that remain in the
> research record are **separation-audit guarantees** (statements that MORPH has
> zero dependencies on those research repositories), not branding.

---

## 1. Positioning

Primary positioning (used verbatim in the README opening and the About field):

```
# MORPH: Toward an LLVM for Mathematics

Compiling Mathematics Instead of Training Models.
Developed with Local LLMs. Empowering Small LLMs. Verified by Lean.
```

Focus areas:

- Mathematical compiler theory
- Mathematical linguistics and information theory
- Certified semantic transformations
- Deterministic bidirectional compilation
- Model-independent mathematical infrastructure
- Local LLM-assisted compiler development
- Reproducible small-model benchmark results

Lean 4 + Mathlib are presented as the **companion formal verification backend**,
not as the primary research contribution. The primary contribution is the
compiler theory, the certified semantic transformations, and the reproducible
small-model experiments.

---

## 2. GitHub metadata (applied)

| Field | Value |
|---|---|
| Repository name | `MORPH` (owner `nllerpark`) |
| Visibility | **public** (flipped from private on final author authorization) |
| About / description | `MORPH: Toward an LLVM for Mathematics. A certified bidirectional mathematical compiler: Python/TeX/discourse <-> Lean 4. Compiling mathematics instead of training models. Independent research by Park Junhu; developed with local LLMs, verified by Lean.` |
| Topics | `lean4`, `mathlib`, `formal-methods`, `theorem-proving`, `compilers`, `mathematical-linguistics`, `formal-verification`, `local-llm`, `program-semantics`, `dependent-types`, `proof-assistants`, `type-theory` |
| License | **BSD 3-Clause** (see [LICENSE](LICENSE)); © 2026 Park Junhu; selected by the author on 2026-12-08; rationale: [LICENSE_RATIONALE.md](LICENSE_RATIONALE.md) |

The About description and topics deliberately avoid AI-generated/AI-solved/
AI-discovered branding. The complete and accurate AI-assistance disclosure is
preserved in the manuscript and in the README section
"Developed with Local LLMs. Empowering Small LLMs. Verified by Lean." and in
`docs/DEVELOPMENT_MODEL_PROVENANCE.md`.

---

## 3. Exact commands (prepared and executed under final authorization)

```bash
# Flip visibility to public and apply About + topics (requires the
# --accept-visibility-change-consequences acknowledgement flag).
gh repo edit nllerpark/MORPH \
  --visibility public \
  --accept-visibility-change-consequences \
  --description "MORPH: Toward an LLVM for Mathematics. A certified bidirectional mathematical compiler: Python/TeX/discourse <-> Lean 4. Compiling mathematics instead of training models. Independent research by Park Junhu; developed with local LLMs, verified by Lean." \
  --add-topic lean4 \
  --add-topic mathlib \
  --add-topic formal-methods \
  --add-topic theorem-proving \
  --add-topic compilers \
  --add-topic mathematical-linguistics \
  --add-topic formal-verification \
  --add-topic local-llm \
  --add-topic program-semantics \
  --add-topic dependent-types \
  --add-topic proof-assistants \
  --add-topic type-theory
```

No GitHub Release object (`gh release create`) has been published in this step;
the repository visibility flip and metadata are the publication action taken
here. A tagged release can be cut later on explicit instruction.

---

## 4. Publication receipt (verified)

| Check | Result |
|---|---|
| `gh repo view nllerpark/MORPH --json visibility` | `PUBLIC` / `isPrivate: false` |
| About description | matches §2 |
| Repository topics | 12 topics applied (see §2) |
| README benchmark section | auto-generated; `report_benchmarks.py --check` passes (42/42 claims reproduced) |
| Compiler baseline | frozen at `1527c98` for `src/`, `src/lean/`, `tests/`; M1–M5 **not** started |

---

## 5. AI-assistance disclosure (authoritative)

MORPH is developed by **locally hosted language models** under explicit human
mathematical direction. Every mathematical claim MORPH produces is checked by
the Lean kernel. The development models and benchmark subject models are
strictly separated and documented in:

- `docs/DEVELOPMENT_MODEL_PROVENANCE.md`
- `benchmarks/development_models.json`
- `docs/MODEL_PROVENANCE.md`
- `benchmarks/models.json`

This project does not claim autonomous recursive self-improvement. Human
mathematical direction and independent Lean verification remain explicit at
every step.
