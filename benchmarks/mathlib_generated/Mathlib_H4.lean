-- source fingerprint: 5401365a3ec362362bc5a690e10443c3ae1d4bd1ffdad31bab58947e61868ea4
-- morph statement hash: c8d0849d5ce517f64cd26dbbc43696187e86bcb77867b5bb245ca73fae10aad0
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace MorphGenerated

theorem bench_ML_H4_measure_union {X : Type} [MeasurableSpace X] (mu : MeasureTheory.Measure X) (A : Set X) (B : Set X) : ((mu (A ∪ B)) ≤ ((mu A) + (mu B))) := by
  have h1 : ((mu (A ∪ B)) ≤ ((mu A) + (mu B))) := by
    exact MeasureTheory.measure_union_le _ _
  exact h1

#check @bench_ML_H4_measure_union
#print axioms bench_ML_H4_measure_union

end MorphGenerated
