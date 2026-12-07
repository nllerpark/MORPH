-- source fingerprint: 8e380af6fd80ee827909fc9f64e79ce48da8899497e7edb29f890a3a361bb9c0
-- morph statement hash: 908ec49edeabe6e9e5b4f29182c5561e21da6fb67239d13bb1f902fa7e3c2609
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace MorphGenerated

theorem bench_ML_M_measure_mono {X : Type} [MeasurableSpace X] (mu : MeasureTheory.Measure X) (A : Set X) (B : Set X) (hsub : (A ⊆ B)) : ((mu A) ≤ (mu B)) := by
  have h1 : ((mu A) ≤ (mu B)) := by
    exact MeasureTheory.measure_mono hsub
  exact h1

#check @bench_ML_M_measure_mono
#print axioms bench_ML_M_measure_mono

end MorphGenerated
