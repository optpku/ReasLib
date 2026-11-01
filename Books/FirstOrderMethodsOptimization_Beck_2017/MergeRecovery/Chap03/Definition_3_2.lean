import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import Mathlib.Analysis.Convex.Basic
import ReasLib.Analysis.Convex.Subdifferential.Basic
import ReasLib.MergeRecovery.PrivateAccess

section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

lemma evalConvexCombo_le_max
    {g₁ g₂ : Module.Dual ℝ E} {z : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • g₁ + b • g₂) z) ≤ max (g₁ z) (g₂ z) := by
  -- Expand point-evaluation into a scalar convex combination and use the standard real estimate.
  simpa [smul_eq_mul] using (Convex.combo_le_max (g₁ z) (g₂ z) ha hb hab)

end
