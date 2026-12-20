/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polar quadratic in the classical Sendov reduction

The real quadratic in the polar integral admits a completed-square formula.
It is nonnegative when the squared direction parameter is at most one and is continuous
in the integration variable.
-/

public section

namespace Sendov.Classical

/-- The quadratic inside the polar integrand, with radius `a`, direction parameter `x`,
and integration variable `t`. -/
@[expose] noncomputable def Ppolar (a x t : ℝ) : ℝ :=
  a ^ 2 + 2 * a * t * x * (1 - a ^ 2) + t ^ 2 * (1 - a ^ 2) ^ 2

/-- Completing the square in the polar quadratic leaves the square of `t * (1 - a ^ 2)`
weighted by `1 - x ^ 2`. -/
lemma Ppolar_eq (a x t : ℝ) :
    Ppolar a x t = (a + t * (1 - a ^ 2) * x) ^ 2 + t ^ 2 * (1 - a ^ 2) ^ 2 * (1 - x ^ 2) := by
  simp only [Ppolar]
  ring

/-- If `x ^ 2 ≤ 1`, the polar quadratic is nonnegative for every real `a` and `t`. -/
lemma Ppolar_nonneg {x : ℝ} (hx : x ^ 2 ≤ 1) (a t : ℝ) : 0 ≤ Ppolar a x t := by
  rw [Ppolar_eq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hx))

/-- For fixed real radius and direction parameters, the polar quadratic is continuous
in the integration variable on all of ℝ. -/
lemma continuous_Ppolar (a x : ℝ) : Continuous fun t : ℝ => Ppolar a x t := by
  simp only [Ppolar]
  fun_prop

end Sendov.Classical
