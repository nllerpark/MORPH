# Quick Start — Verified Runnable Examples (A–F)

Every command below executes directly against the verified files in `examples/`.

## Example A — Python Proof to Verified Lean 4
```bash
./morph verify examples/forward/am_gm_python.py --statement examples/forward/am_gm.tex
```
Compiles `examples/forward/am_gm_python.py`, verifies statement preservation against `examples/forward/am_gm.tex`, checks the Lean 4 kernel & axioms, and reports `Status: PROVED`.

## Example B — TeX Statement + Python Proof Compilation
```bash
./morph parse examples/forward/am_gm.tex --frontend tex
./morph verify examples/forward/pythagorean_cert.py --statement examples/forward/pythagorean_cert.tex
```
Parses the TeX statement into MORPH's unified AST/IR and verifies an exact ground computational certificate.

## Example C — Controlled Mathematical Discourse (Lambek + DRT Anaphora) to Lean 4
```bash
./morph verify examples/forward/anaphora_chain.morph
```
Parses natural-language binders (`Let a, b, c be integers.`) and anaphora (`By the preceding inequality, ...`) via MORPH's noncommutative Lambek chart parser and DRT engine, then verifies the proof in Lean 4's kernel.

## Example D — External Human-Written Lean 4 to Mathematical LaTeX (Zero LLM)
```bash
./morph decompile examples/reverse/human_proofs.lean --theorem human_exists_witness --level exposition --format tex
```
Extracts the elaborated `Lean.Expr` type, proof term, witness (`-x`), and axioms directly from Lean 4 without any MORPH annotations or LLM inference, emitting standard mathematical LaTeX with `% MORPH_SYNC_MANIFEST`.

## Example E — Bidirectional Round-Trip Verification
```bash
./morph roundtrip examples/bidirectional/linear_chain.lean --theorem chain_bound
```
Decompiles an external Lean 4 theorem into controlled mathematical discourse, recompiles it through MORPH's forward pipeline, and verifies the resulting Lean 4 proof in the kernel (`ROUND_TRIP_VERIFIED`).

## Example F — Level 6 Project Document Generation & Synchronization
```bash
./morph document --file examples/project_exposition/mini_project.lean --root-theorem shifted_transitivity --format tex --out /tmp/mini_project.tex
./morph audit-exposition examples/project_exposition/mini_project_generated.tex
./morph sync examples/project_exposition/mini_project_generated.tex --file examples/project_exposition/mini_project.lean
```
Generates a dependency-ordered multi-theorem LaTeX exposition with a provenance appendix, audits its manifest, and checks synchronization against the Lean source.
