# MORPH Round 5 — Bidirectional Semantic Theorems (Theorems A–H & Quotient Laws)

**Epistemic Status**: `VERIFIED THEOREM` (All 8 theorem schemas A–H + quotient retraction machine-checked in Lean 4 with zero `sorry`, zero `admit`, zero custom axioms!)

## 1. Summary of Machine-Checked Bidirectional Theorems

| Schema | Lean 4 Theorem | Module | Exact Formal Guarantee |
|--------|---------------|--------|------------------------|
| **Theorem A (Reverse Statement Soundness)** | `Morph.Reverse.reverse_statement_soundness` | `MorphReverseSemantics.lean` | `decodeLeanProp lp = some sp → ∀ ρ, denoteSourceProp ρ sp ↔ denoteLeanProp ρ lp` |
| **Theorem B (Proof Decompilation Soundness)** | `Morph.Decomp.proof_decompilation_soundness` | `MorphProofDecompilation.lean` | `LeanTyped env Γ p P → NDValid env Γ (decompileProof p) P` |
| **Theorem C (Semantic Generation Soundness)** | `Morph.SemGen.semantic_generation_soundness` | `MorphSemanticGeneration.lean` | `NDValid env Γ d P → DiscourseValid env Γ (genDiscourseProof d) P` (non-circular independent `parseDiscourseToND`) |
| **Theorem D (Forward-Reverse Stability)** | `Morph.Reverse.forward_reverse_semantic_stability` | `MorphReverseSemantics.lean` | `decodeLeanProp (encodeToLeanProp sp) = some sp` on certified scalar/FOL fragment |
| **Theorem E (Reverse-Forward Verification)** | `Morph.Bidirectional.reverse_forward_verification` | `MorphBidirectional.lean` | `LeanTyped env Γ p P → LeanTyped env Γ (recompileND (parseDiscourseToND (genDiscourseProof (decompileProof p)))) P` |
| **Theorem F (Exposition Compression Soundness)** | `Morph.ExpComp.elimUnused_sound`, `eqChain_compression_sound` | `MorphExpositionCompression.lean` | Unused-step elimination & equality-chain fusion preserve validity & goal while reducing step count |
| **Theorem G (Scope Preservation)** | `Morph.Decomp.decompile_scope_preservation` | `MorphProofDecompilation.lean` | Branch-local assumptions `(A :: Γ)` and `(¬A :: Γ)` stay isolated inside case branches |
| **Theorem H (Compositional Decompilation)** | `Morph.Decomp.compositional_decompilation` | `MorphProofDecompilation.lean` | Decompilation commutes structurally with `app`, `andIntro`, and `orElim` |

## 2. Category-Theoretic & Quotient Formulation (`Morph.Bidirectional`)
- **Semantic Equivalence Setoid** (`semEquivSetoid`): `SemEquiv p q := ∀ ρ, denoteSourceProp ρ p ↔ denoteSourceProp ρ q` (proved reflexive, symmetric, transitive).
- **Quotient Retraction (`quotient_roundtrip_id`)**: On `Quotient semEquivSetoid`, `Quotient.mk (roundTripProp p) = Quotient.mk p`.
- **Explicit Scope Boundary**: Unrestricted round-trip syntactic equality on arbitrary dependent types or undecidable higher-order equivalence is NOT claimed; Theorems A–H hold precisely on the formally specified fragments, and general equivalence checking returns `UNKNOWN` when undecidable.
