# Open Obligations

This ledger distinguishes **discharged obligations** from **remaining unresolved
semantic, mathematical, and compiler-correctness obligations** after Round 3.

## Discharged in Round 3

- ~~**Certified translation validation for the untrusted Python compiler**~~ — Implemented
  `src/lean/MorphCertValidator.lean` (`validateStmtCert_sound`, non-circular independent
  source & target denotational semantics, binder-capture check) + `src/morph/passes/cert_builder.py`
  emitting kernel-checked `_cert_valid := by decide` and `_sem_equiv`.
- ~~**Independent kernel-checked `P ↔ Q` statement equivalence certificates**~~ — Implemented
  `src/morph/passes/independent_oracle.py` emitting kernel-checked `<name>_stmt_iff`.
- ~~**General proof scheduling invariance theorem**~~ — Proved `exists_admissible_schedule`,
  `adjacent_swap_preserves_admissible`, `connected_by_independent_swaps`,
  `valid_under_admissible_schedule`, `global_scheduling_invariance`, and
  `scoped_block_scheduling_invariance` in `src/lean/MorphScheduling.lean`.
- ~~**12-category adversarial mutation validation**~~ — 12/12 (100%) detected in
  `tests/test_round3_adversarial.py`, including Lean kernel rejection of corrupted certificates.
- ~~**Controlled 40-theorem multi-model 3-arm blind experiment**~~ — Executed across
  `llama3.1:8b` and `qwen3.5:9b` (240 paired trials, Wilson 95% CIs, paired McNemar p-values).

## Remaining Unresolved Semantic Correspondence Obligations

1. **Mechanized source parser verification**: The initial raw text -> AST parsing step
   (`python_frontend.py`, `tex_frontend.py`, `discourse_frontend.py`) remains in Python;
   `MorphCertValidator` certifies the AST -> Target IR translation once parsed, not raw
   character tokenization/parsing.
2. **Extending `MorphCertValidator` beyond the scalar arithmetic/first-order fragment**:
   Theorems over abstract Mathlib spaces (`InnerProductSpace`, `Matrix`, `Measure`, `LinearMap`,
   `Submodule`) currently use the kernel-checked `P_oracle ↔ Q_emitted` theorem and `#check`
   elaborated-type audit rather than a deep `MorphCertValidator` denotational model.
3. **`Subspace` implicit-instance `stmt_iff` support**: `R2` (`Subspace[InnerSpace]`) skips
   `_stmt_iff` because `K.starProjection` requires `[K.HasOrthogonalProjection]` right after `K`.

## Remaining Unresolved Mathematical & Compiler Obligations

1. **Higher-analysis & full spectral decomposition coverage**: Multi-step $\varepsilon$-$\delta$
   analysis, Lebesgue integration / Dominated Convergence, and existence of orthonormal
   eigenbases remain unsupported in the current DSL/emitter.
2. **TeX frontend parity for research-math notation**: Extending `tex_frontend.py` to inner
   products (`\langle x, y \rangle`), norms (`\|x\|`), measures, limits (`\lim_{n\to\infty}`),
   and matrix/operator expressions.
3. **Further reducing local-LLM syntax/statement friction**: Even with Round 3 improvements
   (`llama3.1:8b` 35%, `qwen3.5:9b` 65% on N=40), remaining failures in Arm B are primarily
   source-syntax and statement-mismatch slips on 8B–9B models; prompt-cached prefix reuse
   will also reduce Arm B's input-token overhead.
4. **Native MLIR `morph` dialect bridge & complexity bounds (S6–S7)**.


---

## Round 4 Open Obligations (Explicit Epistemic Boundaries)

5. **Minimal Surface Parser TCB (`OB-R4-01`)**: Character-level surface lexing (`ast.parse`, TeX tokenizer, discourse sentence segmentation) remains in Python rather than mechanized inside Lean 4 (mitigated by `FrontendTransducerCertificate` De Bruijn AST→IR hashing and `independent_oracle.py`). Round 8 M5a extends the same certified frontend boundary to the TeX proof-environment (theorem environment + `\begin{proof}` documents with line-preserving discourse lowering; `docs/ROUND8_TEX_PROOF_FRONTEND.md`), but the surface-lexing TCB itself is unchanged — **remains open**.
6. **Non-Scalar Certificate Fragment (`OB-R4-02`)**: Extending `MorphCertValidator.lean` (`validateStmtCert_sound`) from scalar arithmetic + first-order logic to Hilbert spaces, matrices, and topological filters. **Partially discharged in Round 8 (M3)**: the **matrices instance** is closed by `src/lean/MorphMatrixCert.lean` — an independent compositional model of exact 2×2 matrices (`Mx4`), fragment syntax, name-erased certificates, executable validator, and kernel-checked soundness theorems (zero `sorry`, zero custom axioms; obligation profile identical to the scalar fragment). Matrix identities over `Mat2[Int/Nat/Rat]` now emit kernel-enforced `_mat_cert_valid := by decide` + `_mat_sem_equiv` obligations; 22 Round 8 M3 tests; report `docs/ROUND8_NONSCALAR_CERTIFICATION.md`. **Hilbert spaces, topological filters, measures, and abstract Mathlib spaces remain open**; matrix literals, `Real`/`Complex` entries, and general dimensions are explicit unsupported cases.
7. **General Multi-Premise Lambek Cut-Elimination & Free Prose (`OB-R4-03`)**: Full cut-elimination for arbitrary multi-premise Lambek contexts and unrestricted textbook mathematical English outside MORPH's lexicon.
8. **Global Minimum-Register DAG Pebbling (`OB-R4-04`)**: Exact optimal `peakLiveContext` scheduling on general DAGs is NP-hard; MORPH uses a monotone admissibility-preserving greedy scheduler.
9. **Hybrid Compact Spec with 1–2 Micro-Examples (`OB-R4-05`)**: Round 4 Arm D showed stripping all worked Python examples saves >51% tokens at the cost of Python DSL formatting accuracy on 8B–9B models; combining compact syntax with 1–2 minimal examples or defaulting to compact Discourse (`Arm E`) is a high-value next optimization.
10. **Intrinsic Mathematical Discovery (`OB-R4-07`)**: By `Morph.Complexity.complexity_transfer_lower_bound` (Theorem E), MORPH transfers administrative Lean complexity (`adminCost`) while conserving genuine mathematical proof invention (`mathCost`).

See `docs/ROUND4_REMAINING_OBLIGATIONS.md` for full details.


---

## Round 5 Open Obligations (Reverse Compilation & Exposition Boundaries)

11. **Metric & Custom Mathlib Constant Decoding (`OB-R5-01`)**: `Dist.dist`, `id`, and custom metatheory inductives currently decode explicitly as `PARTIAL_EXPOSITION` opaque terms (9/102 in benchmark) rather than specialized mathematical notation.
12. ~~**Nonlinear/Field Round-Trip Tactic Directives (`OB-R5-02`)**~~ — **DISCHARGED in Round 6**: 2/10 round-trip targets (`elem_07_am_gm_2`, `elem_11_rat_div_cancel`) now reach `ROUND_TRIP_VERIFIED` with explicit reconstructed justification chains (`By theorem sq_nonneg(a - b)` / `Have h_expand` / `Since …`; `Since hb, h_field`), kernel-verified against the actual Lean 4 compiler (10/10 round-trip targets; `benchmarks/round6_roundtrip_results.json`). Mechanized support: `src/lean/MorphJustification.lean` (J1–J3). See `docs/ROUND6_REMAINING_OBLIGATIONS.md` for new Round 6 obligations (OB-R6-01…OB-R6-04) and the full carried-forward ledger.
13. **General Dependent Type Families (`OB-R5-03`)**: `MorphReverseSemantics.lean` mechanizes scalar arithmetic + FOL; higher dependent types remain explicit opaque objects.
14. **Irrecoverable Tactic & Authorial History (`OB-R5-04`)**: Proved impossible to invert without optional provenance metadata (`Morph.Bidirectional.forward_non_injective_info_loss`).
15. **Empirical Human-Mathematician Comprehension Study (`OB-R5-05`)**: Structural metrics & PRISM audits are measured; actual human comprehension requires an authorized mathematician study (protocol provided in `docs/ROUND5_EXPERIMENTAL_RESULTS.md`).
16. **Undecidability of General Logical Equivalence in `morph sync` (`OB-R5-06`)**: Handled conservatively by returning `UNKNOWN` when neither exact digest, De Bruijn hash, nor structural strengthening/weakening applies.

See `docs/ROUND5_REMAINING_OBLIGATIONS.md`.

---

## Round 6 Open Obligations (Higher-Order Semantics & Certificate Reconstruction)

17. ~~**Tactic-Certificate Families Without Discourse Syntax (`OB-R6-01`)**~~ — **DISCHARGED in Round 8 (M1)**: the ring family emits an explicit normal-form chain (`Have h_nf_lhs` / `Have h_nf_rhs` / `Since h_nf_lhs, h_nf_rhs, h_final`) and the hypothesis-free omega family an explicit difference certificate (`Have h_diff` / `Since h_diff, h_final`), kernel-verified against the actual Lean 4 kernel (10/10 round-trip targets; `benchmarks/round8_roundtrip_results.json`). Mechanized support: `src/lean/MorphArithmetic.lean` (J4 axiom-free; J5 orientation family), engines in `src/morph/reverse/normal_form.py`, 23 Round 8 regression tests. Reconstructed steps are labeled `CERTIFIED_ALTERNATIVE_DERIVATION` (never an exact recovery of `ring`/`omega` internals); sound-but-incomplete boundaries documented in `docs/ROUND8_CERTIFICATE_RECONSTRUCTION.md`.
18. ~~**Case-Split Branch Structure in Controlled Discourse (`OB-R6-02`)**~~ — **DISCHARGED in Round 8 (M2)**: decompiled classical case splits emit `Consider two cases: <cond>.` / `Case 1 (h_pos): …` / `Case 2 (h_neg): …` with the machine-checked condition `PropExpr` (never prose-scraped), DRT scope/discharge gates unchanged, branch conclusions re-derived as kernel-checkable obligations (backed by `scoped_case_split_sound` + `scope_weakening`). Genuine `Nat.rec` induction decoding emits `By induction on <n>:` / `Base case: …` / `Inductive step (k, ih): …` from faithful motive instances computed by capture-avoiding named substitution (`src/morph/semantics/substitution.py`), behind a motive-is-goal gate and a motive-instance consistency gate; unrecognizable shapes yield honest `PARTIAL_EXPLANATION` disclosure (fabricated placeholder branches removed). Kernel-verified: `struct_04_case_sign`, `struct_06_ind_add_zero`, `struct_07_ind_zero_add` all `ROUND_TRIP_VERIFIED` + fully justified; `struct_05_nested_cases` keeps the honest note. 24 Round 8 M2 tests; report `docs/ROUND8_STRUCTURED_DISCOURSE.md`.
19. ~~**Live-Resolution Import-Candidate Coverage (`OB-R6-03`)**~~ — **DISCHARGED in Round 8 (M4)**: a persistent, version-keyed theorem index over the live Mathlib environment (504,733 theorems; 37,769 unsafe names skipped and counted, never indexed; 10,764 modules) sits in front of the legacy per-import-set scan. Exact-name verification elaborates under the indexed declaring module, so genuine theorems outside the legacy import domains now resolve (`abs_real_inner_le_norm` → `Mathlib.Analysis.InnerProductSpace.Basic`, end-to-end Cauchy–Schwarz `PROVED`, kernel-verified, clean axioms); search spans the whole environment with Round-2 ranking compatibility. Every row comes from the live `Lean.Environment` (never fabricated), toolchain/commit/schema changes force fresh state (schema v1→v2 after a head-peeling defect fix), and `MORPH_NO_ENV_INDEX=1` restores the legacy path exactly. 14 Round 8 M4 regression tests; measured costs in `benchmarks/results/round08/env_index_report.json`; report `docs/ROUND8_MATHLIB_SEMANTIC_LINKER.md`. Residual limits (definitions/axioms not indexed, unsafe-name theorems legacy-only, bounded search enrichment, statement-level retrieval only) documented there.
20. **Benchmark Status-Lattice Comparability (`OB-R6-04`)**: Round 6 honesty fixes intentionally shifted reported statuses; historical comparisons must account for the disclosed shift. **Open** (governs Round 8 benchmark comparisons).

See `docs/ROUND6_REMAINING_OBLIGATIONS.md` for full details.
