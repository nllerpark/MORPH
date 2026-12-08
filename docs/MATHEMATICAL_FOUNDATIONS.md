# MORPH Mathematical Foundations

This document defines the formal semantics, type theory, proof-IR calculus,
and verified vs. open metatheoretical properties of the MORPH compiler.

---

## 1. Separation of Concerns

MORPH strictly separates four distinct problems that are routinely conflated:

1. **Semantic Elaboration** — Parsing concrete source notation (Python mathematical
   subset, mathematical TeX, Controlled Mathematical Discourse) into a disambiguated,
   explicitly typed Mathematical AST. Ambiguous notation (unbound variables, missing
   domains, ambiguous inline division) MUST emit explicit obligations or errors; it is
   never silently resolved by guessing a different theorem.
2. **Proof Discovery** — Producing a mathematical argument (steps, witnesses, case
   splits, induction structure, lemma invocations). This may be performed by a human
   author or an ordinary local LLM operating in Python/TeX/discourse without Lean training.
3. **Proof Compilation** — Lowering the typed AST into SSA Typed Proof IR, validating
   lexical scopes and dependency graphs, topologically scheduling independent proof
   nodes within each scope, resolving verified environment theorems, and emitting
   standard Lean 4 source code with line-level source maps.
4. **Proof Verification** — Delegating elaboration, tactic execution, type checking,
   and kernel checking to the existing Lean 4 compiler (`lake env lean`), followed by
   an independent `#print axioms` audit and alpha-canonical statement-preservation check.

MORPH does **not** implement another trusted kernel and does **not** replace Lean 4.

---

## 2. Formal Language, Type Theory, and Categorical Foundations

### 2.1 Curry–Howard and Curry–Howard–Lambek Correspondence

- **Curry–Howard**:
  - Mathematical propositions $P : \mathsf{Prop}$ are types.
  - Proof objects `%h : Proof[P]` are immutable terms inhabiting $P$.
  - Universal quantification $\forall x : \tau,\, P(x)$ corresponds to a dependent
    product $\Pi (x : \tau), P(x)$; existential quantification $\exists x : \tau,\, P(x)$
    corresponds to a dependent pair $\Sigma (x : \tau), P(x)$ (in `Prop`, Lean's `Exists`).
  - Implication $P \to Q$ corresponds to function space; conjunction $P \land Q$ to
    product; disjunction $P \lor Q$ to coproduct; $\bot$ to the empty type.
- **Curry–Howard–Lambek (where applicable)**:
  - For the simply-typed and propositional fragment, contexts $\Delta = (h_1 : P_1, \dots, h_k : P_k)$
    correspond to finite products in a Cartesian Closed Category (CCC), and derivations
    $\Delta \vdash P$ correspond to morphisms $\llbracket \Delta \rrbracket \to \llbracket P \rrbracket$.
  - Weakening (`scope_weakening`) corresponds to precomposition with product projections;
    cut / intermediate `have` steps correspond to morphism composition in the category;
    scoped `case_split` corresponds to the universal property of coproducts / classical
    excluded middle over an indexed slice.
  - Quantified binders extend this to indexed categories / locally Cartesian closed
    fibrations over value contexts $\Gamma$.

### 2.2 Syntax and Types

- **Mathematical Value Types** ($\tau$):
  $$\tau ::= \mathsf{Nat} \mid \mathsf{Int} \mid \mathsf{Rat} \mid \mathsf{Real} \mid \mathsf{Bool} \mid \mathsf{Prop} \mid \mathsf{Set}[\tau] \mid \mathsf{Mat}_2[\tau] \mid \tau_1 \to \tau_2$$
  Lossless numeric widening follows the strict chain $\mathsf{Nat} \hookrightarrow \mathsf{Int} \hookrightarrow \mathsf{Rat} \hookrightarrow \mathsf{Real}$.
  Lossy narrowing and IEEE floating-point types (`float`) are forbidden in formal proofs.

- **Expressions** ($e$): integer and exact rational literals, typed variables,
  unary negation, exact binary arithmetic ($+, -, \cdot, /, \text{pow}$), finite sums
  $\sum_{i=0}^{n} e$, and exact $2 \times 2$ matrix constructors/operations
  ($\det, \operatorname{tr}, (\cdot)^T, +, -, \cdot$).

- **Propositions** ($P$):
  $$P ::= \top \mid \bot \mid X \mid e_1 \bowtie e_2 \mid e \in S \mid \neg P \mid P_1 \land P_2 \mid P_1 \lor P_2 \mid P_1 \to P_2 \mid P_1 \leftrightarrow P_2 \mid \forall x:\tau,\, P \mid \exists x:\tau,\, P$$
  where $\bowtie \in \{=, \neq, <, \le, >, \ge\}$.

### 2.3 Contexts, Binding, and Natural Deduction / Sequent Structure

Judgments use a split context $\Gamma ; \Delta$:
- $\Gamma$: lexical value typing context mapping bound variable names to types $\tau$.
- $\Delta$: lexical proof context mapping immutable SSA proof identifiers `%h` to
  propositions $P$ already assumed or derived in the current or enclosing lexical scope.

Core inference rules realized by MORPH IR nodes:
- **Binder introduction (`Let`)**: $\Gamma \vdash e : \tau$ extends $\Gamma$ with $x : \tau$.
- **Hypothesis introduction (`Assume`)**: extends $\Delta$ with `%h : Proof[P]`.
- **Cut / Lemma (`Have`)**: given $\Gamma ; \Delta|_{\text{deps}} \vdash P$ via a verified
  rule/tactic or environment theorem, extends $\Delta$ with `%h : Proof[P]`.
- **Scoped Case Analysis (`CaseSplit`)**:
  $$\frac{\Gamma ; \Delta, h_+ : C \vdash G \qquad \Gamma ; \Delta, h_- : \neg C \vdash G}{\Gamma ; \Delta \vdash G}$$
  Hypotheses defined inside either child region are lexically isolated and cannot escape
  to sibling branches or the enclosing scope.
- **Structural Induction (`Induction` on $n : \mathsf{Nat}$)**:
  $$\frac{\Gamma ; \Delta \vdash P(0) \qquad \Gamma, k:\mathsf{Nat} ; \Delta, \text{ih} : P(k) \vdash P(k+1)}{\Gamma, n:\mathsf{Nat} ; \Delta \vdash P(n)}$$
- **Contradiction Elimination (`Contradiction`)**: from $\Gamma ; \Delta|_{\text{deps}} \vdash \bot$, derive any $G$.
- **Exact Computational Certificate (`Certify`)**: for a closed decidable proposition $P$,
  kernel-checked `decide` yields $\vdash P$ with zero axioms.

### 2.4 SSA Proof Values and Scoped Dependency Graphs

Every proof step binds a single immutable SSA identifier (`%h1 : Proof[...]`).
Within a lexical region (scope $s$), proof nodes form a directed acyclic graph $G_s = (V_s, E_s)$
where $(u, v) \in E_s$ iff node $v$ depends on SSA value $u$ defined in scope $s$.
Cycle detection rejects circular proof dependencies; Kahn's topological sort produces a
dependency-preserving schedule within each scope without ever flattening child regions
(`CaseSplitNode`, `InductionNode`) into an unscoped global DAG.

### 2.5 Compilation Relation and Target Interpretation

Let $\mathcal{F} \in \{\text{Python}, \text{TeX}, \text{Discourse}\}$ be a source frontend.
The compilation pipeline is the partial relation:
$$s \xrightarrow{\text{parse}_{\mathcal{F}}} \text{AST} \xrightarrow{\text{lower + norm}} \text{IR} \xrightarrow{\text{typecheck + dep}} \text{IR}_{\text{sched}} \xrightarrow{\text{emit}} L \xrightarrow{\text{Lean 4 + audit}} \text{Kernel Judgment}$$

In `lean4-std` mode (when Mathlib is not present in `lake-manifest.json`), `Real`
lowers to an arbitrary linearly ordered field:
`{R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]`,
whose non-vacuity is formally witnessed by `Rat` (`Morph.ordered_field_nonvacuous`).
Any algebraic/order theorem proved for all linearly ordered fields holds for $\mathbb{R}$;
analytic constructs requiring Dedekind completeness (`sin`, `cos`, `exp`, `ln`, `sqrt`)
are explicitly rejected with `UNSUPPORTED_WITHOUT_MATHLIB` rather than approximated.

---

## 3. Established Formal Guarantees vs. Unproved Obligations

### 3.1 Machine-Checked Theorems (Zero `sorry`, Zero Custom Axioms)

Verified in Lean 4.36.0 (`lake build Morphed`):

| Property | Lean Theorem | Module | Axioms |
|---|---|---|---|
| End-to-end 8-boundary composition integrity | `representation_boundary_integrity` | `src/lean/RepresentationBoundary.lean` | `[propext]` |
| Full type preservation & progress (`Morphed.Expr`) | `Morph.Metatheory.morphed_type_soundness` | `src/lean/MorphMetatheory.lean` | `[propext, Quot.sound]` |
| Backend proof soundness of SSA IR blocks | `Morph.Metatheory.validBlock_sound` | `src/lean/MorphMetatheory.lean` | `[propext, Classical.choice, Quot.sound]` |
| Scoped case-analysis soundness | `Morph.Metatheory.scoped_case_split_sound` | `src/lean/MorphMetatheory.lean` | `[propext, Classical.choice, Quot.sound]` |
| Scope preservation (weakening) | `Morph.Metatheory.scope_weakening` | `src/lean/MorphMetatheory.lean` | none |
| Dependency-preserving independent-step scheduling | `Morph.Metatheory.independent_swap_sound` | `src/lean/MorphMetatheory.lean` | `[propext, Classical.choice, Quot.sound]` |
| Frontend independence under equal normalized IR | `Morph.Metatheory.frontend_independence` | `src/lean/MorphMetatheory.lean` | none |
| Statement preservation (no weakening/substitution) | `Morph.Metatheory.statement_preservation` | `src/lean/MorphMetatheory.lean` | none |
| Runtime ordered-field, finite-sum, and 2×2 matrix lemmas | `Morph.sq_nonneg`, `Morph.am_gm_two`, `Morph.gauss_sum_nat`, `Morph.Mat2.det_mul`, ... | `src/lean/MorphRuntime.lean` | standard Lean axioms only |

## 4. Round 3: Certified Translation Validation & Scoped Scheduling Invariance

### 4.1 Certified Translation Validation (`src/lean/MorphCertValidator.lean`)

To close the trust gap identified in [`docs/ROUND1_AUDIT.md`](ROUND1_AUDIT.md) without
rewriting the Python compiler inside Lean, Round 3 adopts **certified translation validation**:
the Python compiler may be untrusted, and emits a structured `TranslationCertificate`
(`Morph.Cert.StmtCert`) checked by a Lean-verified Boolean validator `validateStmtCert`:

- **Independent Source Semantics**: `SourceExpr`, `SourceProp`, `SourceTy` with
  compositional denotation `denoteSourceExpr : ValEnv → SourceExpr → Rat` and
  `denoteSourceProp : ValEnv → SourceProp → Prop` (supporting `Nat`/`Int`/`Rat` domains,
  `+`, `-`, `*`, `/`, `sq`, lossless coercions `coeNatInt`/`coeIntRat`, all 6 comparison
  relations `=`, `≠`, `<`, `≤`, `>`, `≥`, boolean connectives, and `∀`/`∃` quantifiers).
- **Independent Target Semantics**: `TargetExpr`, `TargetProp`, `TargetTy` with
  separate canonical denotation `denoteTargetExpr` / `denoteTargetProp` (`le`/`lt` only,
  `pow2`, explicit `add (neg _)` lowering, alpha-renamed binders).
- **Non-Circular Semantic Equivalence**:
  $$\mathsf{SemanticallyEquivalent}(\text{src}, \text{tgt}) \;\triangleq\; \forall \rho : \mathsf{ValEnv},\; \llbracket \text{src} \rrbracket_{\text{src}}(\rho) \iff \llbracket \text{tgt} \rrbracket_{\text{tgt}}(\rho)$$
  Semantic equivalence is **never** defined in terms of `validateStmtCert`.
- **Machine-Checked Soundness Theorem** (`Morph.Cert.validateStmtCert_sound`, zero `sorry`,
  axioms: `[propext, Classical.choice, Quot.sound]`):
  $$\mathsf{validateStmtCert}(\text{src}, \text{tgt}, \text{cert}) = \mathsf{true} \implies \mathsf{SemanticallyEquivalent}(\text{src}, \text{tgt})$$
  Binder-capture freedom (`noBinderCapture`) is checked explicitly at every quantifier
  introduction and proved to preserve `EnvAgrees` (`envAgrees_cons`).

### 4.2 Independent `P ↔ Q` Statement Certificates (`src/morph/passes/independent_oracle.py`)

For theorems spanning both `lean-core` and `lean-mathlib`, an independent source-AST oracle
(separate from `lean_emitter.py`) emits a kernel-checked Lean theorem
`<name>_stmt_iff : (P_oracle) ↔ (Q_emitted)` verified directly by Lean's kernel.

### 4.3 Scoped Proof Scheduling Invariance (`src/lean/MorphScheduling.lean`)

Generalizing Round 1's `independent_swap_sound`, `MorphScheduling.lean` defines a unified
dependency relation `dependsOn` covering explicit dependencies (`explicitDeps`), implicit
dependencies (`implicitDeps`: local `let` bindings, typeclass/constraint producers), and
shared scoped metavariables (`metavarDeps`), and proves (zero `sorry`, zero custom axioms):

1. `exists_admissible_schedule`: Every finite acyclic proof block admits a dependency-preserving
   admissible permutation.
2. `adjacent_swap_preserves_admissible`: Swapping two adjacent independent nodes preserves admissibility.
3. `connected_by_independent_swaps`: Any two admissible schedules of the same proof nodes are
   connected by a finite chain of adjacent independent swaps (`SwapChain`).
4. `valid_under_admissible_schedule`: Every admissible schedule of locally justified nodes
   establishes all proof obligations (`[propext]` only).
5. `global_scheduling_invariance` & `scoped_block_scheduling_invariance`: All admissible schedules
   are globally semantically invariant, lifting compositionally across nested `caseSplit` and
   `induction` lexical scopes without flattening dependent scopes into an unscoped DAG.

---

## 5. Explicit Epistemic Boundaries (Round 3)

1. **Kernel-verified mathematical results**: All individual compiled theorems across Round 1
   (12/12), Round 2 Mathlib A–O + H1–H5 (20/20), and Round 3 Research Math R1–R10 (10/10),
   plus all Lean library modules (`Morphed`, `SemanticIntegrity`, `RepresentationBoundary`,
   `MorphRuntime`, `MorphMetatheory`, `MorphCertValidator`, `MorphScheduling`) — zero `sorry`,
   zero custom axioms.
2. **Verified certificate-checker guarantees**: Within the `Morph.Cert` arithmetic/first-order
   fragment, any theorem whose emitted `_cert_valid` passes `decide` in Lean's kernel carries
   a kernel-checked proof of `SemanticallyEquivalent src tgt` via `validateStmtCert_sound`,
   independent of trusting the Python compiler.
3. **Experimentally supported compiler behavior**: 12/12 adversarial mutation detection (100%),
   live Mathlib linking, and the controlled 40-theorem × 3-arm × 2-model blind experiment
   (`llama3.1:8b`: MORPH 14/40 vs Direct Lean 1/40 vs Assisted Lean 6/40; `qwen3.5:9b`:
   MORPH 26/40 vs Direct Lean 5/40 vs Assisted Lean 3/40).
4. **Unresolved semantic correspondence**: The initial AST parsing step (raw Python/TeX text
   -> `SourceProp`) is implemented in Python and not yet mechanized inside Lean; theorems
   using Mathlib spaces/matrices/measures outside `Morph.Cert`'s scalar fragment rely on the
   independent `P_oracle ↔ Q_emitted` Lean theorem and `#check` elaborated-type audit rather
   than `Morph.Cert.validateStmtCert`.
5. **Unsupported mathematical fragments**: Unrestricted natural-language mathematics, full
   epsilon-delta real analysis, integration/measure-theoretic convergence theorems (DCT/MCT),
   arbitrary floating-point numerics, and full TeX syntax for Hilbert/measure spaces.



---

## 6. Round 4 Mathematical Linguistics, Information Theory & Proof Representation Complexity

Round 4 extends the Lean 4 metatheory library from 7 to **11 machine-checked modules (24 Lake build jobs, 0 errors, 0 warnings, 27 new verified declarations, zero `sorry`/custom axioms)**:

1. **Noncommutative Lambek Calculus, Montague Semantics & Categorical Unification (`src/lean/MorphLambek.lean`)**:
   - Proof-relevant directional sequent calculus `LambekSeq` (`A \ B`, `A / B`, `A ⊗ B`).
   - Exact residuation bijections (`left_residuation`, `right_residuation`) and strict compositionality (`compositionality_rdiv`, `compositionality_ldiv`).
   - Counterexample `grammatical_not_logically_valid` separating grammaticality from provability.
   - Semantic category laws (`sem_id_comp`, `sem_comp_id`, `sem_comp_assoc`) and functorial compilation (`compile_preserves_id`).
2. **Discourse Representation Theory, Attribute Constraints & Binding-Aware De Bruijn Transducers (`src/lean/MorphDiscourse.lean`)**:
   - Structured DRS `D = (U, C, H, B, E, O)` with well-formedness invariants (`introEntity_preserves_wf`, `introAssumption_preserves_wf`, `deriveEstablished_preserves_wf`) and branch discharge (`discharged_hyp_inaccessible`).
   - Partial mathematical division soundness under nonzero attribute constraint (`attr_div_sound`).
   - Capture-avoiding De Bruijn tree transducers (`transduceExpr_preserves_denotation`, `transduceProp_preserves_denotation`).
3. **Information Theory, PRISM Sufficiency & MDL (`src/lean/MorphInformation.lean`)**:
   - Zero Bayes-risk loss under deterministic semantic preservation (`det_preservation_implies_zero_risk_loss`).
   - Counterexample `sufficiency_not_logical_validity` separating semantic sufficiency from logical validity.
   - Constructive zero-distortion compression lower bound (`fin_pigeonhole`, `zero_distortion_cardinality_bound`: `m ≤ k`).
   - Amortized MDL dominance (`mdl_amortized_dominance`) and unamortized spec-overhead counterexample (`mdl_overhead_counterexample`).
4. **Proof Representation Complexity, Peak Live Context & DAG Sharing (`src/lean/MorphRepComplexity.lean`)**:
   - Vector cost `(mathCost, adminCost)` and Theorems A–F (`certified_representation_transfer`, `admin_transfer_and_separation`, `complexity_transfer_lower_bound`).
   - Context-pressure scheduling reduction (`context_pressure_scheduling_reduction`: `peakLiveContext` `2 → 1`).
   - Scope-respecting common subproof sharing soundness (`dag_sharing_sound`).

See `docs/ROUND4_COMPLETE_THEOREMS.md`, `docs/ROUND4_COUNTEREXAMPLES.md`, and `docs/ROUND4_PRISM_INTEGRATION.md` for complete formal details.

---

## 7. Round 5 Bidirectional Semantics, Proof Decompilation & Human Exposition Theory

Round 5 extends the machine-checked Lean 4 metatheory from 11 to **16 modules (34 Lake build jobs, 0 errors, 0 warnings, 23 new verified declarations, zero `sorry`/custom axioms)**:

1. **Reverse Mathematical Semantics (`src/lean/MorphReverseSemantics.lean`)**: `decodeLeanExpr_sound`, **Theorem A** (`reverse_statement_soundness`), **Theorem D** (`forward_reverse_semantic_stability`), and opaque/Nat-sub safety (`unsupported_never_approximated`).
2. **Curry–Howard Proof-Term Decompilation (`src/lean/MorphProofDecompilation.lean`)**: **Theorem B** (`proof_decompilation_soundness`), `recompileND_sound`, **Theorem H** (`compositional_decompilation`), and **Theorem G** (`decompile_scope_preservation`).
3. **Reverse Semantic Generation (`src/lean/MorphSemanticGeneration.lean`)**: **Theorem C** (`semantic_generation_soundness` via non-circular independent `parseDiscourseToND`) and one-to-many realization (`discourse_non_uniqueness`).
4. **Certified Exposition Compression & Human Complexity (`src/lean/MorphExpositionCompression.lean`)**: **Theorem F1** (`elimUnused_sound`), **Theorem F2** (`eqChain_compression_sound`), and vector-cost tradeoff (`shortest_not_clearest_tradeoff`).
5. **Bidirectional Quotient, Information Loss & PRISM Sufficiency (`src/lean/MorphBidirectional.lean`)**: **Theorem E** (`reverse_forward_verification`), semantic quotient retraction (`quotient_roundtrip_id`), non-injectivity impossibility (`forward_non_injective_info_loss`), PRISM deterministic exposition sufficiency (`prism_det_exposition_sufficiency`), and sufficiency-vs-validity counterexample (`statistical_sufficiency_not_proof_validity`).

See `docs/ROUND5_BIDIRECTIONAL_THEOREMS.md`, `docs/ROUND5_COMPLETE_THEOREMS.md`, and `docs/ROUND5_COUNTEREXAMPLES.md`.

---

## 8. Round 6: Justification-Preserving Round-Trip & Trust-Boundary Closure

Round 6 extended the machine-checked library from 16 to **17 modules (36 Lake build jobs at the time, 0 errors, 0 warnings)** with `src/lean/MorphJustification.lean`:

1. **J1 `sos_chain_inference_preserving`**: premise-driven soundness of the emitted sum-of-squares AM-GM discourse chain over any ordered field.
2. **J2 `chain_premises_kernel_discharged`**: every premise of an emitted chain is itself a `MorphRuntime` theorem — the kernel discharges the premises, not the emitter.
3. **J3 `loose_fragment_not_inferential`**: a kernel-checked Int counterexample (x=5, y=z=1) proving the structural AM-GM fragment gate necessary — a loose "AM-GM-shaped" fragment is *not* inferential, so the gate cannot be dropped.

Executable Round 6 mechanisms (historical record at `83e0674`: 89/89 tests, 10/10 kernel-verified round trips): vacuous-QED elimination with `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` ledger obligations; opaque tactic-certificate wrapper suppression; structural (not substring) AM-GM fragment gate; live-environment-first theorem resolution (never emits `Morph.*` names into a Mathlib target); `field_simp <;> ring` sequencing repair.

---

## 9. Round 8: Certificate Reconstruction, Structured Discourse, Certified Matrix Semantics, Environment-Backed Linking & the TeX Proof Frontend

Round 8 extended the library from 17 to **19 machine-checked modules (40 Lake build jobs, 0 errors, 0 warnings; 338 machine-counted top-level declarations, 142 `theorem`/`lemma`)** and discharged OB-R6-01, OB-R6-02, OB-R6-03 while advancing OB-R4-02:

1. **Arithmetic Certificate Reconstruction (`src/lean/MorphArithmetic.lean`, M1 — OB-R6-01 discharged)**: J4 `normal_form_chain_sound` (axiom-free) and the J5 family `difference_certificate_{lt,le,gt,ge,eq,ne}` (`[propext, Quot.sound]`). Executable side: an exact integer-polynomial engine (`src/morph/reverse/normal_form.py`) computes ring normal forms and hypothesis-free integer difference certificates without invoking Lean's `ring`/`omega`; emitted chains are kernel-adjudicated on round trip. Every reconstructed step is labeled `CERTIFIED_ALTERNATIVE_DERIVATION` — a kernel-verified alternative derivation is never misrepresented as recovery of the original tactic execution history; non-constant differences honestly yield no certificate (sound-but-incomplete).
2. **Structured Case Analysis & Induction (M2 — OB-R6-02 discharged, no new modules)**: genuine `Nat.rec` induction decoding with faithful motive instances computed by a capture-avoiding named-substitution engine (`src/morph/semantics/substitution.py`), behind a motive-is-goal gate and a motive-instance consistency gate; classical case splits carry the machine-checked condition `PropExpr` (never prose-scraped). Branch composition is backed by the existing `scoped_case_split_sound` + `scope_weakening`; unrecognizable induction shapes yield honest `PARTIAL_EXPLANATION` disclosure — fabricated placeholder branches were removed.
3. **Certified Exact 2×2 Matrix Fragment (`src/lean/MorphMatrixCert.lean`, M3 — advances OB-R4-02)**: an independent compositional model of exact 2×2 matrices (`Mx4`, `denoteMat`/`denoteScal`/`denoteMatProp`) with non-circular equivalence `MatSemanticallyEquivalent` (direct semantic bi-implication under the independent denotation), two-environment soundness (`MatEnvAgrees` + `validateMatStmtCert_sound`), a kernel capture guard (`noBinderCapture`), and faithful bridges to the runtime matrix model (`evalMat2_eq_denoteMat`, axiom-free). Matrix identities now emit kernel-enforced `_mat_cert_valid := by decide` + `_mat_sem_equiv` obligations. Hilbert spaces, topological filters, measures, and abstract Mathlib spaces remain open; matrix literals, `Real`/`Complex` entries, and general dimensions are explicit unsupported cases — infinite-dimensional objects are never silently replaced by finite-dimensional ones.
4. **Environment-Backed Mathlib Semantic Linker (M4 — OB-R6-03 discharged, no new modules)**: a persistent, version-keyed theorem index over the live Lean+Mathlib environment (504,733 theorems indexed; 37,769 unsafe names skipped and counted, never indexed; 10,764 modules; schema v2 after a head-peeling defect fix). Exact-name verification elaborates hits under their indexed declaring module; search spans the whole environment; every row comes from the live `Lean.Environment` (never fabricated); `MORPH_NO_ENV_INDEX=1` restores the legacy path exactly. The source model receives mathematical theorem *descriptions*; the linker never fabricates declaration names and distinguishes exact retrieval from new proof construction.
5. **TeX Proof-Environment Frontend (M5a, no new modules)**: two proof shapes — (P1) a theorem/lemma/proposition environment that uniquely fixes name, binders, hypotheses, and conclusion plus a bare `\begin{proof}` environment contributing proof steps only, and (P2) a proof-environment-only document whose body is a complete controlled mathematical discourse document with inline TeX mathematics. Lowering is line-preserving (diagnostics point at original TeX lines), gated by explicit statement-integrity checks (`TEX_PROOF_STATEMENT_CONFLICT`, `TEX_PROOF_GOAL_MISMATCH`, `MISSING_CONCLUSION`) and brace tightening (`UNBALANCED_BRACES`). Fragment-level certification reuses the `FrontendTransducerCertificate` De Bruijn AST→IR hash and `independent_oracle.py`; the surface-lexing TCB (OB-R4-01) is unchanged and remains open — no unrestricted TeX compilation is claimed.

---

## 10. Integrated Mathematical Framework

The MORPH frameworks are not an unrelated collection of techniques; they compose into one mathematical language compiler:

- **Mathematical linguistics** (noncommutative Lambek calculus, Montague compositional semantics, DRT, attribute grammars) supplies the surface→meaning layer: which derivations are grammatical, which references are in scope, and where hypotheses are introduced and discharged. Grammaticality is deliberately kept distinct from provability (`grammatical_not_logically_valid`).
- **Mathematical logic and type theory** (Curry–Howard, Curry–Howard–Lambek, natural deduction, the scoped Typed Proof IR) supplies the intermediate representation and its metatheory: progress and type preservation, scope preservation, branch discharge, and justification-preserving proof transformations.
- **Information theory** quantifies what must survive compilation: deterministic semantic preservation implies zero Bayes-risk loss; constructive zero-distortion bounds and amortized MDL results delimit what no representation can beat; `sufficiency_not_logical_validity` and `statistical_sufficiency_not_proof_validity` keep statistical sufficiency from being mistaken for logical correctness.
- **Proof representation complexity** separates the two costs every representation carries, `C(π) = (mathCost(π), adminCost(π))`: certified representation transfer moves administrative complexity into the compiler while conserving genuine mathematical invention — a formal result inside the cost model's scope, not an unrestricted claim about mathematical discovery.
- **Graph theory** turns scoped dependencies into a scheduling calculus: dependency DAGs with explicit, implicit, and metavariable edges, acyclicity, linear extensions, adjacent-transposition connectivity, antichain width bounds, and proved scheduling invariance under scope-respecting transformations.
- **Certified translation and independent semantics** anchor trust: source and target denotations are defined independently, semantic equivalence is a non-circular bi-implication, and certificates are re-checked by the Lean kernel per compiled theorem — successful compilation is never conflated with semantic equivalence.
- **Bidirectional compilation** closes the loop: reverse statement soundness, proof-term decompilation, semantic generation, quotient retraction, and the non-injectivity information-loss impossibility together delimit exactly which directions of translation are information-preserving.
- **Algebraic certificate reconstruction** gives the human reader the mathematical argument: normal-form chains, difference certificates, SOS chains, and field-cancellation certificates, always labeled as certified alternative derivations rather than fabricated tactic histories.
- **Formalized negative results** are load-bearing boundaries, not limitations to apologize for: grammaticality ≠ provability; sufficiency ≠ validity; structural gates are necessary; compression overhead can defeat naive MDL dominance; the shortest representation need not be the clearest; non-injective elaboration prevents complete surface-history recovery; unsupported expressions are never silently approximated.

Human mathematical direction, LLM-assisted development, and independent Lean verification remain distinct roles throughout: the compiler manages representation and certified transformation; the Lean kernel is the sole verification authority; no component claims to have discovered the mathematics.
