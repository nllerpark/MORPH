-- source fingerprint: c4000c62bc46ead6fc32cd402ea6f5781ec4ddd7ca214ff5785a987caeeb4443
-- morph statement hash: cf70f9b757bdf5c8c4e3d80dddb239501ff3c6f67487732045791c81b6f7d813
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem research_R8_exact_rat_cert : (((((1 : Rat) / (2 : Rat)) ^ 2) + (((1 : Rat) / (3 : Rat)) ^ 2)) < ((1 : Rat) / (2 : Rat))) := by
  have h1 : (((((1 : Rat) / (2 : Rat)) ^ 2) + (((1 : Rat) / (3 : Rat)) ^ 2)) < ((1 : Rat) / (2 : Rat))) := by
    norm_num
  exact h1

#check @research_R8_exact_rat_cert
#print axioms research_R8_exact_rat_cert

theorem research_R8_exact_rat_cert_stmt_iff : ((((((1 : Rat) / (2 : Rat)) ^ 2) + (((1 : Rat) / (3 : Rat)) ^ 2)) < ((1 : Rat) / (2 : Rat)))) ↔ ((((((1 : Rat) / (2 : Rat)) ^ 2) + (((1 : Rat) / (3 : Rat)) ^ 2)) < ((1 : Rat) / (2 : Rat)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
