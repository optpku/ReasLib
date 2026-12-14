import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

lemma one_add_inv_log {X : ℝ} (X_ge : 3 ≤ X) : (1 + (Real.log X)⁻¹) < 2 := by
  rw [← one_add_one_eq_two]
  refine (add_lt_add_iff_left (1 : ℝ)).mpr (inv_lt_one_of_one_lt₀ ?_)
  exact (Real.lt_log_iff_exp_lt (by linarith : 0 < X)).mpr
    (Real.exp_one_lt_three.trans_le X_ge)
