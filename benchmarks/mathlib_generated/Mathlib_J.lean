-- source fingerprint: b1b337934e658be05d61af60ce895955969edc7b54999672a6f368f23b178a18
-- morph statement hash: f2f5d01782b91bb48d4850ec5edc8eac0f351196ffe9812e247ebefa930950cf
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.ModEq

namespace MorphGenerated

theorem bench_ML_J_mod_arith (a : Int) (b : Int) (c : Int) (d : Int) (n : Int) (h1 : (a ≡ b [ZMOD n])) (h2 : (c ≡ d [ZMOD n])) : ((a * c) ≡ (b * d) [ZMOD n]) := by
  have h3 : ((a * c) ≡ (b * d) [ZMOD n]) := by
    first | exact Int.ModEq.add h1 h2 | exact Int.ModEq.mul h1 h2
  exact h3

#check @bench_ML_J_mod_arith
#print axioms bench_ML_J_mod_arith

end MorphGenerated
