# MORPH Round 5 — Complete Ledger of Machine-Checked Theorems

**Verification Command**: `lake build Morphed` (**34/34 jobs, 16 Lean 4 modules, 0 errors, 0 warnings**) + `#print axioms` audit on all 23 new Round 5 declarations.
**Zero `sorry`, zero `admit`, zero `sorryAx`, zero custom axioms.**

## Round 5 New Lean 4 Metatheory Theorems (23 Declarations across 5 Modules)

### Module 12: `src/lean/MorphReverseSemantics.lean` (`Morph.Reverse`)
| # | Declaration | Axioms | Establishes |
|---|-------------|--------|-------------|
| 1 | `decodeLeanExpr_sound` | Standard Lean | Expression reverse decoding preserves exact `Rat` denotation |
| 2 | `reverse_statement_soundness` (**Theorem A**) | Standard Lean | `decodeLeanProp lp = some sp → ∀ ρ, denoteSourceProp ρ sp ↔ denoteLeanProp ρ lp` |
| 3 | `decode_encode_expr` | `propext`, `Quot.sound` | `decodeLeanExpr (encodeToLeanExpr se) = some se` |
| 4 | `forward_reverse_semantic_stability` (**Theorem D**) | `propext`, `Quot.sound` | `decodeLeanProp (encodeToLeanProp sp) = some sp` |
| 5 | `unsupported_never_approximated` | None | `lopaque` and `lnatSub` decode to `none` |

### Module 13: `src/lean/MorphProofDecompilation.lean` (`Morph.Decomp`)
| # | Declaration | Axioms | Establishes |
|---|-------------|--------|-------------|
| 6 | `proof_decompilation_soundness` (**Theorem B**) | `propext` | `LeanTyped env Γ p P → NDValid env Γ (decompileProof p) P` |
| 7 | `recompileND_sound` | `propext` | `NDValid env Γ d P → LeanTyped env Γ (recompileND d) P` |
| 8 | `compositional_decompilation` (**Theorem H**) | None | `decompileProof` commutes structurally with `app`, `andIntro`, `orElim` |
| 9 | `decompile_scope_preservation` (**Theorem G**) | `propext` | Branch-local assumptions remain isolated inside child scopes |

### Module 14: `src/lean/MorphSemanticGeneration.lean` (`Morph.SemGen`)
| # | Declaration | Axioms | Establishes |
|---|-------------|--------|-------------|
| 10 | `interp_genPhrase` | `propext` | `interpPhrase (genPhrase P) = P` |
| 11 | `parse_genDiscourseProof` | `propext` | `parseDiscourseToND (genDiscourseProof d) = d` |
| 12 | `semantic_generation_soundness` (**Theorem C**) | `propext` | `NDValid env Γ d P → DiscourseValid env Γ (genDiscourseProof d) P` |
| 13 | `discourse_non_uniqueness` | None | Distinct surface phrases realize identical semantics |

### Module 15: `src/lean/MorphExpositionCompression.lean` (`Morph.ExpComp`)
| # | Declaration | Axioms | Establishes |
|---|-------------|--------|-------------|
| 14 | `elimUnusedSteps_length_le` | `propext` | Unused-step elimination never increases step count |
| 15 | `elimUnused_sound` (**Theorem F1**) | `propext` | Retains all valid steps & goal steps while reducing length |
| 16 | `eqChain_compression_sound` (**Theorem F2**) | `propext` | Transitive equality-chain fusion preserves validity & shrinks equations (`1 < 2`) |
| 17 | `shortest_not_clearest_tradeoff` | None | Shortest symbolic exposition ≠ lowest reader reconstruction effort |

### Module 16: `src/lean/MorphBidirectional.lean` (`Morph.Bidirectional`)
| # | Declaration | Axioms | Establishes |
|---|-------------|--------|-------------|
| 18 | `reverse_forward_verification` (**Theorem E**) | `propext` | Full `Lean → ND → Discourse → Parse → Lean` round-trip preserves typing of `P` under `Γ` |
| 19 | `roundTripProp_semEquiv` | Standard Lean | `SemEquiv (roundTripProp p) p` |
| 20 | `quotient_roundtrip_id` | Standard Lean | Bidirectional retraction identity on `Quotient semEquivSetoid` |
| 21 | `forward_non_injective_info_loss` | None | Non-injectivity of elaboration: authorial notes & style irrecoverable without provenance |
| 22 | `prism_det_exposition_sufficiency` | None | Deterministic inferential sufficiency preserves exact query entailment |
| 23 | `statistical_sufficiency_not_proof_validity` | None | Counterexample: sufficiency alone never guarantees logical validity |

All 11 prior Round 1–4 Lean modules remain preserved and clean.
