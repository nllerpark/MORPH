# MORPH Round 4 — Complete Ledger of Machine-Checked Theorems

**Verification Command**: `lake build Morphed` (24/24 jobs, 0 errors, 0 warnings) + `#print axioms` audit on all 27 declarations.
**Zero `sorry`, zero `admit`, zero `sorryAx`, zero custom axioms.**

## 1. Round 4 New Lean 4 Metatheory Theorems (27 Declarations across 4 Modules)

### Module 8: `src/lean/MorphLambek.lean` (`Morph.Linguistics`)
| # | Theorem / Def | Status | Axioms | What It Establishes |
|---|---------------|--------|--------|---------------------|
| 1 | `compositionality_rdiv` | `VERIFIED THEOREM` | None | Strict Montague compositionality for right division `A / B` |
| 2 | `compositionality_ldiv` | `VERIFIED THEOREM` | None | Strict Montague compositionality for left division `A \ B` |
| 3 | `left_residuation` | `VERIFIED THEOREM` | None | Exact bijection `(A ⊗ B → C) ≃ (B → A \ C)` |
| 4 | `right_residuation` | `VERIFIED THEOREM` | None | Exact bijection `(A ⊗ B → C) ≃ (A → C / B)` |
| 5 | `grammatical_not_logically_valid` | `VERIFIED THEOREM` (`COUNTEREXAMPLE`) | None | Valid Lambek derivation (`"Therefore False"`) can denote `False` |
| 6 | `sem_id_comp` | `VERIFIED THEOREM` | None | Left identity law for semantic morphisms |
| 7 | `sem_comp_id` | `VERIFIED THEOREM` | None | Right identity law for semantic morphisms |
| 8 | `sem_comp_assoc` | `VERIFIED THEOREM` | None | Associativity law for semantic morphism composition |
| 9 | `compile_preserves_id` | `VERIFIED THEOREM` | None | Functorial identity preservation of unary Lambek compilation |

### Module 9: `src/lean/MorphDiscourse.lean` (`Morph.Discourse`)
| # | Theorem | Status | Axioms | What It Establishes |
|---|---------|--------|--------|---------------------|
| 10 | `introEntity_preserves_wf` | `VERIFIED THEOREM` | None | Introducing an entity preserves `DRSWellFormed` |
| 11 | `introAssumption_preserves_wf` | `VERIFIED THEOREM` | None | Introducing an assumption preserves `DRSWellFormed` |
| 12 | `deriveEstablished_preserves_wf` | `VERIFIED THEOREM` | Standard Lean (`propext`, `Classical.choice`, `Quot.sound`) | Deriving an established fact from accessible items preserves `DRSWellFormed` |
| 13 | `discharged_hyp_inaccessible` | `VERIFIED THEOREM` | Standard Lean | Discharged branch hypotheses are provably inaccessible outside their closed branch |
| 14 | `attr_div_sound` | `VERIFIED THEOREM` | Standard Lean | Under nonzero denominator constraint `b ≠ 0`, partial math division equals Lean totalized division |
| 15 | `transduceExpr_preserves_denotation` | `VERIFIED THEOREM` | Standard Lean | Binding-aware De Bruijn expression transducer preserves denotation in all environments |
| 16 | `transduceProp_preserves_denotation` | `VERIFIED THEOREM` | Standard Lean | Binding-aware De Bruijn proposition transducer preserves truth under quantifiers |

### Module 10: `src/lean/MorphInformation.lean` (`Morph.Information`)
| # | Theorem | Status | Axioms | What It Establishes |
|---|---------|--------|--------|---------------------|
| 17 | `det_preservation_implies_zero_risk_loss` | `VERIFIED THEOREM` | Standard Lean | Deterministic lossless semantic encoding incurs zero Bayes-risk loss |
| 18 | `sufficiency_not_logical_validity` | `VERIFIED THEOREM` (`COUNTEREXAMPLE`) | Standard Lean | Exact semantic sufficiency ($I(M;X\mid Z)=0$) does NOT imply logical validity |
| 19 | `fin_pigeonhole` | `VERIFIED THEOREM` | `propext`, `Quot.sound` | Constructive pigeonhole principle `Function.Injective (f : Fin n → Fin k) → n ≤ k` |
| 20 | `zero_distortion_cardinality_bound` | `VERIFIED THEOREM` | Standard Lean | Zero-distortion compression of $m$ meanings requires $\ge m$ codewords (`m ≤ k`) |
| 21 | `mdl_amortized_dominance` | `VERIFIED THEOREM` | `propext`, `Quot.sound` | Amortized MDL dominance for corpus size $N$ exceeding spec-overhead crossover $N^*$ |
| 22 | `mdl_overhead_counterexample` | `VERIFIED THEOREM` (`COUNTEREXAMPLE`) | `propext`, `Quot.sound` | Unamortized spec overhead ($N=1$) can make total description length worse than direct target |

### Module 11: `src/lean/MorphRepComplexity.lean` (`Morph.Complexity`)
| # | Theorem | Status | Axioms | What It Establishes |
|---|---------|--------|--------|---------------------|
| 23 | `certified_representation_transfer` | `VERIFIED THEOREM` (Theorem A) | None | Bounded-cost valid source proof compiles via certified compiler to valid target proof |
| 24 | `admin_transfer_and_separation` | `VERIFIED THEOREM` (Theorems B & D) | `propext`, `Quot.sound` | Linear administrative complexity transfer & $\Omega(n)$ total-cost separation |
| 25 | `complexity_transfer_lower_bound` | `VERIFIED THEOREM` (Theorem E) | Standard Lean | Conservation lower bound: deterministic compiler cannot exceed $S \cdot D$ distinguishable outcomes |
| 26 | `context_pressure_scheduling_reduction` | `VERIFIED THEOREM` | Standard Lean | Reordering independent proof chains strictly reduces `peakLiveContext` (`1 < 2`) |
| 27 | `dag_sharing_sound` | `VERIFIED THEOREM` | `propext`, `Quot.sound` | Common subproof deduplication preserves validity equivalence while reducing step count |

## 2. Preserved Round 1–3 Lean 4 Modules (7 Modules, All Clean)
`Morphed.lean`, `SemanticIntegrity.lean`, `RepresentationBoundary.lean`, `MorphRuntime.lean`, `MorphMetatheory.lean`, `MorphCertValidator.lean` (`validateStmtCert_sound`), and `MorphScheduling.lean` (`exists_admissible_schedule`, `adjacent_swap_preserves_admissible`, `connected_by_independent_swaps`, `valid_under_admissible_schedule`, `global_scheduling_invariance`, `scoped_block_scheduling_invariance`).
