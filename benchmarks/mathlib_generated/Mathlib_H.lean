-- source fingerprint: 2ff201f3b18eb207b56f1f2f954117cca0f19a2b8672875ba2aa8de07cb4174a
-- morph statement hash: ead8bdff7e6c6dd18c00f0c5a401c6c2505a2fa9cb1ffc120442ea4ab32c7709
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Hom.Defs

namespace MorphGenerated

theorem bench_ML_H_group_hom {G : Type} [Group G] {H : Type} [Group H] (f : (G →* H)) (x : G) (y : G) : ((f (x * (y)⁻¹)) = ((f x) * ((f y))⁻¹)) := by
  have h1 : ((f (x * (y)⁻¹)) = ((f x) * ((f y))⁻¹)) := by
    simp [map_mul, map_one, map_inv, mul_assoc]
  exact h1

#check @bench_ML_H_group_hom
#print axioms bench_ML_H_group_hom

end MorphGenerated
