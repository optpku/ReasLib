module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.NormNum

public section

open scoped ENNReal

/-- The squared norm in ℓ² is the sum of the squared coordinate norms. -/
theorem lp.norm_sq_eq_tsum {ι E : Type*} [NormedAddCommGroup E]
    (v : lp (fun _ : ι ↦ E) 2) : ‖v‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
