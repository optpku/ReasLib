/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import ReasLib.Algebra.Order.Ring.Quadratic

/-!
# Real powers of normalized quadratics

Real powers of a normalized quadratic are continuous for nonnegative exponents.
Multiplying by a natural power of the variable gives a continuous, interval-integrable function.
-/

public section

namespace Real

/-- For real coefficients `c` and `A`, a natural weight `k`, and a nonnegative real
exponent `e`, the function `t ↦ t ^ k * normalizedQuadratic c A t ^ e` is continuous
on ℝ and hence interval integrable. -/
lemma continuous_pow_mul_normalizedQuadratic_rpow (c A : ℝ) (k : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Continuous fun t : ℝ => t ^ k * normalizedQuadratic c A t ^ e := by
  have hQ : Continuous fun t : ℝ => normalizedQuadratic c A t := by
    simp only [normalizedQuadratic]
    fun_prop
  have hk : Continuous fun t : ℝ => t ^ k := by fun_prop
  exact hk.mul ((Real.continuous_rpow_const he).comp hQ)

end Real
