/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extrema of a Gaussian factor

The real function `t ↦ t * exp (-t²)` attains its global maximum at
`√2 / 2`. Subtracting it from one gives a function that attains its minimum
on the closed unit interval at the same point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

@[expose] public section

namespace Real

/-- The real function that subtracts the Gaussian term `t * exp (-(t ^ 2))` from one. -/
noncomputable def oneSubMulExpNegSq (t : ℝ) : ℝ :=
  1 - t * Real.exp (-(t ^ 2))

/-- The function `t ↦ t * exp (-(t ^ 2))` attains its global maximum at `sqrt 2 / 2`. -/
theorem isMaxOn_mul_exp_neg_sq :
    IsMaxOn (fun t : ℝ ↦ t * Real.exp (-(t ^ 2))) Set.univ (Real.sqrt 2 / 2) := by
  rw [isMaxOn_univ_iff]
  intro t
  have hsqrt2_sq : (Real.sqrt 2 : ℝ) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have h_xstar_sq : ((Real.sqrt 2 / 2 : ℝ) ^ 2) = 1 / 2 := by
    nlinarith [hsqrt2_sq]
  have h_quad : Real.sqrt 2 * t ≤ t ^ 2 + 1 / 2 := by
    nlinarith [sq_nonneg (t - Real.sqrt 2 / 2), hsqrt2_sq]
  have h_exp : t ^ 2 + 1 / 2 ≤ Real.exp (t ^ 2 - 1 / 2) := by
    have h_add : t ^ 2 - 1 / 2 + 1 ≤ Real.exp (t ^ 2 - 1 / 2) :=
      Real.add_one_le_exp (t ^ 2 - 1 / 2)
    nlinarith
  have h_bound : Real.sqrt 2 * t ≤ Real.exp (t ^ 2 - 1 / 2) :=
    le_trans h_quad h_exp
  have h_mul :
      Real.sqrt 2 * (t * Real.exp (-(t ^ 2))) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h_mul' :=
      mul_le_mul_of_nonneg_right h_bound (le_of_lt (Real.exp_pos (-(t ^ 2))))
    calc
      Real.sqrt 2 * (t * Real.exp (-(t ^ 2)))
          = (Real.sqrt 2 * t) * Real.exp (-(t ^ 2)) := by ring
      _ ≤ Real.exp (t ^ 2 - 1 / 2) * Real.exp (-(t ^ 2)) := h_mul'
      _ = Real.exp (-(1 / 2 : ℝ)) := by
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
  have hsqrt2_pos : 0 < Real.sqrt 2 := by
    positivity
  have h_factor :
      Real.sqrt 2 * ((Real.sqrt 2 / 2) * Real.exp (-(1 / 2 : ℝ))) =
        Real.exp (-(1 / 2 : ℝ)) := by
    calc
      Real.sqrt 2 * ((Real.sqrt 2 / 2) * Real.exp (-(1 / 2 : ℝ))) =
          ((Real.sqrt 2 : ℝ) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ)) := by ring
      _ = Real.exp (-(1 / 2 : ℝ)) := by
        norm_num [hsqrt2_sq]
  have h_peak :
      t * Real.exp (-(t ^ 2)) ≤
        (Real.sqrt 2 / 2) * Real.exp (-(1 / 2 : ℝ)) := by
    have h_scaled :
        Real.sqrt 2 * (t * Real.exp (-(t ^ 2))) ≤
          Real.sqrt 2 * ((Real.sqrt 2 / 2) * Real.exp (-(1 / 2 : ℝ))) := by
      calc
        Real.sqrt 2 * (t * Real.exp (-(t ^ 2)))
            ≤ Real.exp (-(1 / 2 : ℝ)) := h_mul
        _ = Real.sqrt 2 * ((Real.sqrt 2 / 2) * Real.exp (-(1 / 2 : ℝ))) := by
          symm
          exact h_factor
    exact le_of_mul_le_mul_left h_scaled hsqrt2_pos
  simpa only [h_xstar_sq] using h_peak

/-- The function `t ↦ 1 - t * exp (-(t ^ 2))` attains its minimum on the closed unit
interval at `sqrt 2 / 2`. -/
theorem isMinOn_oneSubMulExpNegSq_unitInterval :
    IsMinOn oneSubMulExpNegSq (Set.Icc (0 : ℝ) 1) (Real.sqrt 2 / 2) := by
  rw [isMinOn_iff]
  intro t _
  exact sub_le_sub_left (isMaxOn_univ_iff.mp isMaxOn_mul_exp_neg_sq t) 1

end Real
