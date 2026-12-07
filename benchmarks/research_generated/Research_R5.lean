-- source fingerprint: 5248523663a6e96a86852f125177d145ae79ae24e3add67081004e6a48e529f5
-- morph statement hash: f84db834961ee6dd2f279d5bb5bc86866658aefed55e45f16c0107f8284a1993
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem research_R5_schur_complement (a : ℝ) (b : ℝ) (c : ℝ) (x : ℝ) (y : ℝ) (ha : (0 < a)) (hschur : (0 ≤ ((a * c) - (b ^ 2)))) : (0 ≤ (((a * (x ^ 2)) + (((2 * b) * x) * y)) + (c * (y ^ 2)))) := by
  have h1 : ((a * (((a * (x ^ 2)) + (((2 * b) * x) * y)) + (c * (y ^ 2)))) = ((((a * x) + (b * y)) ^ 2) + (((a * c) - (b ^ 2)) * (y ^ 2)))) := by
    ring
  have h2 : (0 ≤ (((a * x) + (b * y)) ^ 2)) := by
    positivity
  have h3 : (0 ≤ (((a * c) - (b ^ 2)) * (y ^ 2))) := by
    nlinarith
  have h4 : (0 ≤ (a * (((a * (x ^ 2)) + (((2 * b) * x) * y)) + (c * (y ^ 2))))) := by
    linarith
  have h5 : (0 ≤ (((a * (x ^ 2)) + (((2 * b) * x) * y)) + (c * (y ^ 2)))) := by
    nlinarith
  exact h5

#check @research_R5_schur_complement
#print axioms research_R5_schur_complement

theorem research_R5_schur_complement_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (∀ (c : ℝ), (∀ (x : ℝ), (∀ (y : ℝ), ((0 < a) → ((0 ≤ ((a * c) - (b ^ 2))) → (0 ≤ (((a * (x ^ 2)) + (((2 * b) * x) * y)) + (c * (y ^ 2)))))))))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (∀ (c : ℝ), (∀ (x : ℝ), (∀ (y : ℝ), ((0 < a) → ((0 ≤ ((a * c) - (b ^ 2))) → (0 ≤ (((a * (x ^ 2)) + (((2 * b) * x) * y)) + (c * (y ^ 2)))))))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
