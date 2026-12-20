/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExactPenaltyRun

/-!
# Geometric growth of the exact penalty parameter

An exact penalty run multiplies the penalty parameter by ten at every transition to
a new stage. At every reached stage k ≥ 1, including a terminal stage, the parameter
therefore equals the initial parameter times 10 raised to the power k − 1.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

public section

namespace ReasLib.Optimization.Constraints.ExactPenalty.Run

/-- At every reached positive stage, successive tenfold increases give the penalty parameter
explicitly in terms of its initial value. This also holds for the terminal stage. -/
theorem penaltyParameter_eq_pow_mul_initial_of_reached {n m : ℕ} (method : Run n m)
    {k : ℕ} (hk : 1 ≤ k) (hreached : method.reached k) :
    method.penaltyParameter k = (10 : ℝ) ^ (k - 1) * method.initialPenaltyParameter := by
  induction k, hk using Nat.le_induction with
  | base => simpa using method.penaltyParameter_one
  | succ k hk ih =>
      have hp := method.reached_of_reached_succ hk hreached
      have ha := (method.reached_succ_iff_not_terminatedAt hk hp).1 hreached
      rw [method.penaltyParameter_update_eq hk hp ha, ih hp]
      have hindex : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hindex, pow_succ]
      ring

end ReasLib.Optimization.Constraints.ExactPenalty.Run
