-- source fingerprint: a13bd2b073800d7d1872510eab71ee011d85e2b84ba9f4ad1c996bad425e1b72
-- morph statement hash: e1edab5b2dbcc7b5d398200a74ca3583d07cd115a2b8741477987e489dc508af
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem bench_ML_I_ring_identity {R : Type} [CommRing R] (a : R) (b : R) : (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3))) := by
  have h1 : (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3))) := by
    ring
  exact h1

#check @bench_ML_I_ring_identity
#print axioms bench_ML_I_ring_identity

end MorphGenerated
