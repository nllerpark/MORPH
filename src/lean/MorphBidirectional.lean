import Std
import MorphReverseSemantics
import MorphProofDecompilation
import MorphSemanticGeneration
import MorphExpositionCompression

/-!
# MORPH Round 5 — Bidirectional Semantics, Quotient Retractions, Information Loss & PRISM Sufficiency (`Morph.Bidirectional`)

Proves (zero `sorry`, zero `admit`, zero custom axioms):
- **Theorem E (`reverse_forward_verification`)**: Decompiling a verified Lean proof term
  to controlled mathematical discourse, independently parsing it back, and recompiling it
  yields a verified Lean proof term establishing the exact same proposition under `Γ`.
- **Quotient Round-Trip Law (`quotient_roundtrip_id`)**: On the semantic quotient modulo
  `SemEquiv`, forward-then-reverse equals the identity map on equivalence classes.
- **Information Loss / Non-Injectivity Counterexample (`forward_non_injective_info_loss`)**:
  Two distinct source proofs (differing in authorial comment/variable naming) elaborate
  to identical kernel proof objects; hence no reverse function can recover lost syntactic
  or historical information without optional provenance metadata.
- **PRISM Deterministic Inferential Sufficiency (`prism_det_exposition_sufficiency`)**:
  If exposition `T` is inferentially sufficient for proof `P` under background theory `K`,
  every mathematical query `Q` derivable from `(K, T)` is derivable from `(K, P)`.
- **PRISM Statistical vs Logical Counterexample (`statistical_sufficiency_not_proof_validity`)**:
  A representation can be statistically/deterministically sufficient for an encoding while
  failing logical validity.
-/

namespace Morph.Bidirectional

open Morph.Cert
open Morph.Reverse
open Morph.Decomp
open Morph.SemGen

/-- **Theorem E (Reverse-Forward Verification)**:
    Starting from any verified Lean proof `Γ ⊢_Lean p : P`, decompiling to natural deduction,
    generating controlled mathematical discourse, independently parsing that discourse back,
    and recompiling to Lean produces a valid Lean proof of the exact same `P` under `Γ`. -/
theorem reverse_forward_verification {env : ThmEnv} {Γ : List LProp} {p : LeanProofTerm} {P : LProp}
    (ht : LeanTyped env Γ p P) :
    LeanTyped env Γ (recompileND (parseDiscourseToND (genDiscourseProof (decompileProof p)))) P := by
  have hnd : NDValid env Γ (decompileProof p) P := proof_decompilation_soundness ht
  have hdisc : DiscourseValid env Γ (genDiscourseProof (decompileProof p)) P :=
    semantic_generation_soundness hnd
  exact recompileND_sound hdisc

/-! ## Semantic Equivalence Quotient & Partial Isomorphism Law -/

/-- Semantic equivalence on supported `SourceProp` statements. -/
def SemEquiv (p q : SourceProp) : Prop :=
  ∀ ρ : ValEnv, denoteSourceProp ρ p ↔ denoteSourceProp ρ q

instance semEquivSetoid : Setoid SourceProp where
  r := SemEquiv
  iseqv := {
    refl  := fun _ _ => Iff.rfl
    symm  := fun h ρ => (h ρ).symm
    trans := fun h1 h2 ρ => (h1 ρ).trans (h2 ρ)
  }

/-- Round-trip operator `D_Lean ∘ E_Lean` lifted to `SourceProp` (always `some` on supported fragment). -/
def roundTripProp (p : SourceProp) : SourceProp :=
  (decodeLeanProp (encodeToLeanProp p)).getD p

theorem roundTripProp_semEquiv (p : SourceProp) : SemEquiv (roundTripProp p) p := by
  unfold roundTripProp
  rw [forward_reverse_semantic_stability]
  intro _; exact Iff.rfl

/-- **Quotient Bidirectional Retraction**:
    On the semantic quotient `Quotient semEquivSetoid`, `roundTripProp` induces the identity. -/
theorem quotient_roundtrip_id (p : SourceProp) :
    Quotient.mk semEquivSetoid (roundTripProp p) = Quotient.mk semEquivSetoid p :=
  Quotient.sound (roundTripProp_semEquiv p)

/-! ## Information Loss & Impossibility of Exact Syntactic/Historical Reversal -/

/-- Source proof carrying authorial metadata (variable naming / exposition comment) alongside kernel term. -/
structure AnnotatedSourceProof where
  authorNote : String
  varStyle   : String
  coreTerm   : LeanProofTerm
  deriving Repr, DecidableEq

/-- Kernel elaboration erases authorial comments and surface variable naming style. -/
def elaborate (sp : AnnotatedSourceProof) : LeanProofTerm := sp.coreTerm

/-- **Information-Loss Impossibility Theorem (`forward_non_injective_info_loss`)**:
    Two distinct source proofs `s1 ≠ s2` elaborate to the exact same kernel proof object;
    therefore NO reverse compiler `g : LeanProofTerm → AnnotatedSourceProof` can invert
    elaboration to recover original authorial comments or variable style in general. -/
theorem forward_non_injective_info_loss :
    ∃ (s1 s2 : AnnotatedSourceProof),
      s1 ≠ s2 ∧
      elaborate s1 = elaborate s2 ∧
      ¬ (∃ g : LeanProofTerm → AnnotatedSourceProof, g (elaborate s1) = s1 ∧ g (elaborate s2) = s2) := by
  let s1 : AnnotatedSourceProof := ⟨"Use symmetry", "alpha_beta", .triv⟩
  let s2 : AnnotatedSourceProof := ⟨"Direct calculation", "x_y", .triv⟩
  refine ⟨s1, s2, ?_, rfl, ?_⟩
  · intro h
    have hnote : s1.authorNote = s2.authorNote := congrArg AnnotatedSourceProof.authorNote h
    exact absurd hnote (by decide)
  · rintro ⟨g, h1, h2⟩
    have heq : s1 = s2 := by
      calc s1 = g (elaborate s1) := h1.symm
           _  = g (elaborate s2) := rfl
           _  = s2               := h2
    have hnote : s1.authorNote = s2.authorNote := congrArg AnnotatedSourceProof.authorNote heq
    exact absurd hnote (by decide)

/-! ## PRISM Deterministic Inferential Sufficiency for Human Expositions -/

/-- Background-relative entailment relation `Entails K A Q` (abstracting a deductive closure). -/
structure BackgroundClosure (Obj Query : Type) where
  Entails : Obj → Query → Prop

/-- Deterministic inferential sufficiency of exposition `T` for formal proof `P` under `K`:
    every query `Q` answerable from `T` is sound wrt `P`, and every target query in `TargetQ`
    answerable from `P` remains answerable from `T`. -/
def InferentiallySufficient {Obj Query : Type} (K : BackgroundClosure Obj Query)
    (TargetQ : Query → Prop) (P T : Obj) : Prop :=
  (∀ q, K.Entails T q → K.Entails P q) ∧
  (∀ q, TargetQ q → K.Entails P q → K.Entails T q)

/-- **PRISM Deterministic Exposition Sufficiency**:
    An inferentially sufficient exposition `T` preserves exact answerability over `TargetQ`
    without introducing any unsound claim outside `P`. -/
theorem prism_det_exposition_sufficiency {Obj Query : Type} (K : BackgroundClosure Obj Query)
    (TargetQ : Query → Prop) (P T : Obj)
    (hsuff : InferentiallySufficient K TargetQ P T)
    (q : Query) (hq : TargetQ q) :
    K.Entails T q ↔ K.Entails P q :=
  ⟨hsuff.1 q, hsuff.2 q hq⟩

/-- **Counterexample: Sufficiency ≠ Proof Validity**:
    An identity exposition of an unprovable claim (`False`) is trivially sufficient
    for every query wrt the unprovable object, yet establishes no valid theorem. -/
theorem statistical_sufficiency_not_proof_validity :
    ∃ (K : BackgroundClosure Prop Prop) (P T : Prop),
      InferentiallySufficient K (fun _ => True) P T ∧ ¬ P := by
  let K : BackgroundClosure Prop Prop := ⟨fun A Q => A → Q⟩
  refine ⟨K, False, False, ?_, fun h => h⟩
  exact ⟨fun _ h => h, fun _ _ h => h⟩

end Morph.Bidirectional
