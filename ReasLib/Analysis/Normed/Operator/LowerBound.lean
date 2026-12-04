/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Lower norm bounds for linear operators

An invertible continuous linear map controls the norm of its input by
the norm of its output times the operator norm of its inverse. A continuous
linear equivalence also gives a lower bound with the reciprocal inverse
norm. A real linear operator with lower bound `γ₀ > 0` retains a lower
bound of `γ₀ / 2` under a perturbation of operator norm at most `γ₀ / 2`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapters 1, 3, 5, and 12.
-/

public section

namespace ContinuousLinearMap

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [NormedSpace ℝ Point]
variable [NormedAddCommGroup Multiplier] [NormedSpace ℝ Multiplier]

/-- If `T` has positive lower norm bound `γ0` and `‖S - T‖ ≤ γ0 / 2`, then `S` has
lower norm bound `γ0 / 2`. -/
lemma half_mul_norm_le_of_norm_sub_le
    (S T : Multiplier →L[ℝ] Point)
    {γ0 : ℝ}
    (hγ0_pos : 0 < γ0)
    (hT : ∀ y : Multiplier, γ0 * ‖y‖ ≤ ‖T y‖)
    (hclose : ‖S - T‖ ≤ γ0 / 2) :
    ∀ y : Multiplier, (γ0 / 2) * ‖y‖ ≤ ‖S y‖ := by
  intro y
  -- The perturbation term is controlled by the operator norm of `S - T`.
  have hpert :
      ‖(S - T) y‖ ≤ (γ0 / 2) * ‖y‖ := by
    calc
      ‖(S - T) y‖ ≤ ‖S - T‖ * ‖y‖ := (S - T).le_opNorm y
      _ ≤ (γ0 / 2) * ‖y‖ := by
        gcongr
  -- Rewrite `T y` through `S y` and the perturbation, then absorb the error.
  have htri :
      ‖T y‖ ≤ ‖S y‖ + ‖(S - T) y‖ := by
    calc
      ‖T y‖ = ‖S y - (S - T) y‖ := by
        simp
      _ ≤ ‖S y‖ + ‖(S - T) y‖ := norm_sub_le _ _
  nlinarith only [hT y, hpert, htri, hγ0_pos]

end ContinuousLinearMap
