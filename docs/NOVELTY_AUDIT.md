# Novelty Audit

The MORPH project aims to **reduce formalization complexity** without claiming
universal superiority over existing Lean automation.  This audit documents the
novel contributions and clarifies what is **not** claimed as novel.

## Claimed contributions

* A **Semantic Integrity Layer** that cryptographically binds generated Lean
  files to their source programs.
* A **minimal typed arithmetic language** with a clean Lean encoding and a
  straightforward translation pipeline.
* A **framework for tracking proof obligations** (see `PROOF_LEDGER.md`).

## Existing work

* **Lean's kernel** already provides type‑checking, evaluation, and proof
  verification.
* **Mathlib** supplies a rich library of arithmetic lemmas, tactics (`norm_num`,
  `ring`), and automation that can solve many of the example theorems.
* **Compiler‑style translations** (e.g., `lean4`'s `#eval`, `#reduce`) are
  standard; MORPH's translation is a thin wrapper around these mechanisms.

## Evidence against over‑claiming

* No performance benchmarks are presented; we only report correctness of the
  identity translation.
* The SIL relies on a simple hash fingerprint, which is a well‑known technique
  and does not constitute a new proof method.
* All formal theorems are either proved by `simp` or left as *open obligations*.

The audit demonstrates that MORPH builds on established Lean infrastructure and
does not assert novelty beyond the integration of these components.

