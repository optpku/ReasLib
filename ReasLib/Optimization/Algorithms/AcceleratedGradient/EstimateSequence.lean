/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extracting an objective bound from an estimate sequence

A weighted model inequality bounds the objective value multiplied by a
positive denominator divided by four. Replacing the prox value by its
upper bound and dividing by the positive weight gives an explicit
objective estimate. In the accelerated smoothing application the
denominator is `(N + 1) * (N + 2)`, exposing the reciprocal quadratic
factor in the bound.

## References

* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions* (2005), Section 4.
-/

namespace ReasLib.Optimization

/-- A weighted model upper bound for `(denom / 4) * y` and a bound `d ≤ D` on
the prox value give an upper bound on `y` when `denom`, `L` and `σ` are positive. -/
public theorem objective_le_of_weighted_model_bound {denom y L σ d D model : ℝ}
    (hdenom : 0 < denom) (hL : 0 < L) (hσ : 0 < σ)
    (hmodel : (denom / 4) * y ≤ (L / σ) * d + model / 2)
    (hd : d ≤ D) :
    y ≤ (4 * L * D) / (σ * denom) + (2 / denom) * model := by
  have hupper := hmodel.trans
    (add_le_add (mul_le_mul_of_nonneg_left hd (div_nonneg hL.le hσ.le)) le_rfl)
  calc
    y = (4 / denom) * ((denom / 4) * y) := by field_simp [hdenom.ne']
    _ ≤ (4 / denom) * ((L / σ) * D + model / 2) :=
      mul_le_mul_of_nonneg_left hupper (div_nonneg (by norm_num) hdenom.le)
    _ = _ := by field_simp [hdenom.ne', hσ.ne'] <;> ring

end ReasLib.Optimization
