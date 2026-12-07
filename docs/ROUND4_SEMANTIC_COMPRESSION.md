# MORPH Round 4 — Zero-Distortion Semantic Compression & Common Subproof Sharing

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphRepComplexity.lean`, `src/lean/MorphInformation.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/information/semantic_compression.py`)

## 1. Two-Level Sound Semantic Compression

Round 4 implements two orthogonal, strictly semantics-preserving compression mechanisms:

### Level 1: Common Subproof Sharing (Proof DAG Compression)
- **`VERIFIED THEOREM` (`Morph.Complexity.dag_sharing_sound`)**: For any decidable proposition equivalence `[BEq P] [LawfulBEq P]` and validity predicate `Holds : P → Prop`:
  $$\big((\forall p \in l,\; \mathrm{Holds}\, p) \iff (\forall p \in \mathrm{dedupProofs}\, l,\; \mathrm{Holds}\, p)\big) \;\land\; |\mathrm{dedupProofs}\, l| \le |l|.$$
- **Executable Pass (`compress_proof_dag` in `src/morph/information/semantic_compression.py`)**:
  - Canonicalizes every `HaveNode` proposition via `alpha_canonical_prop(normalize_prop(prop))`.
  - Within each lexical scope (and inheriting enclosing scopes, NEVER hoisting across `CaseSplitNode` or `InductionNode` branches), eliminates duplicate subproof derivations and rewrites all downstream `deps` / `implicit_deps` references to the canonical earlier proof handle.
- **Deterministic Ablation (`benchmarks/round4_ablation_results.json`)**:
  - `dag_dup_3x`: IR nodes **4 → 2 (-50.0%)**, IR bytes **457 → 294 (-35.7%)**, Lean kernel PROVED.
  - `dag_dup_chain_4x`: IR nodes **5 → 3 (-40.0%)**, IR bytes **573 → 415 (-27.6%)**, Lean kernel PROVED.

### Level 2: Compact Canonical Prompt/Spec Compression (Attacking Round 3's MDL Overhead)
Round 3's controlled experiment revealed that re-sending the 2,796-byte (`~699` est. tokens) `MORPH_SOURCE_SPEC.md` uncached on every theorem caused Arm B to consume 4× more input tokens than Direct Lean (exactly illustrating `Morph.Information.mdl_overhead_counterexample`).

Round 4 constructs `COMPACT_MORPH_SPEC` (`docs/MORPH_SOURCE_SPEC_COMPACT.md`):
- **Full Round 3 Spec**: 2,796 bytes / 699 est. tokens
- **Compact Round 4 Spec**: 832 bytes / 208 est. tokens
- **Measured Compression Ratio**: **70.24% reduction** while preserving 100% of MORPH's supported Python proof syntax (zero semantic distortion).

## 2. Hard Compression Lower Bound

By `Morph.Information.zero_distortion_cardinality_bound`, compression cannot continue indefinitely without introducing ambiguity or distortion: any zero-distortion code for $m$ distinct mathematical meanings requires at least $m$ distinct encodings ($\lceil \log_2 m \rceil$ bits). MORPH therefore compresses *redundant syntax* (duplicate subproofs, verbose prompt prose) while strictly forbidding any lossy compression of theorem statements or proof obligations.
