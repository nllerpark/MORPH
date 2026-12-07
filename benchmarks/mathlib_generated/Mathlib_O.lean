-- source fingerprint: 6e797722e65b218f01520585f271a9ca4865bd15a77e3fa65fcf4284cb5c2a50
-- morph statement hash: d668eebcbed85ebfb6c989bec16d7791fcfe05255fd159ed55c63d609407537c
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem bench_ML_O_induction (n : Nat) : (n < (2 ^ n)) := by
  induction n with
  | zero =>
    have h0 : (0 < (2 ^ 0)) := by
      norm_num
    exact h0
  | succ k ih =>
    have h1 : ((k + 1) < (2 ^ (k + 1))) := by
      omega
    exact h1

#check @bench_ML_O_induction
#print axioms bench_ML_O_induction

end MorphGenerated
