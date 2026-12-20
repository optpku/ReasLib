/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Radius bounds for optimization methods

If a method's objective error after `N` steps is bounded by
`2 γ₁ / √(N (N + 1))` times the initial distance to a reference
point, a known radius `R` gives a uniform bound over all starts
within that radius. The module also defines the a priori radius
estimate `f(x₀) / γ₀`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

public section

/-- For a positive natural iteration count, a nonnegative coefficient and a uniform
method estimate on points within a radius imply the corresponding radius-scaled
output bound. -/
theorem method_output_suboptimality_le_of_radius
    {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (S : ℕ+ → ℝ → E → E) (γ₁ : ℝ) (N : ℕ+) (R : ℝ)
    (xStar : E) (hγ₁_nonneg : 0 ≤ γ₁)
    (h_method :
      ∀ x_0 : E, ‖x_0 - xStar‖ ≤ R →
        f (S N R x_0) - f xStar ≤
          (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * ‖x_0 - xStar‖) :
    ∀ x_0 : E, ‖x_0 - xStar‖ ≤ R →
      f (S N R x_0) - f xStar ≤
        (2 * γ₁ * R) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
  intro x_0 hx_0
  have h_method_bound := h_method x_0 hx_0
  have hN_pos : 0 < (N : ℝ) := by
    exact_mod_cast N.2
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
    apply Real.sqrt_pos.2
    have hN_succ_pos : 0 < (N : ℝ) + 1 := by linarith
    exact mul_pos hN_pos hN_succ_pos
  have hcoeff_nonneg :
      0 ≤ (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) := by
    have htwo_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    exact div_nonneg (mul_nonneg htwo_nonneg hγ₁_nonneg) hsqrt_pos.le
  have h_scaled_radius :
      (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * ‖x_0 - xStar‖ ≤
        (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * R := by
    exact mul_le_mul_of_nonneg_left hx_0 hcoeff_nonneg
  have h_target_form :
      (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * R =
        (2 * γ₁ * R) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  calc
    f (S N R x_0) - f xStar
        ≤ (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * ‖x_0 - xStar‖ := h_method_bound
    _ ≤ (2 * γ₁ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * R := h_scaled_radius
    _ = (2 * γ₁ * R) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := h_target_form

universe u

/-- The a priori radius estimate is the objective value at the base point `x0`
divided by the supplied real scalar `γ₀`, equivalently `γ₀⁻¹ * f x0`. -/
@[expose] noncomputable def aPrioriRadiusEstimate {X : Type u}
    (f : X → ℝ) (γ₀ : ℝ) (x0 : X) : ℝ :=
  f x0 / γ₀

/-- The a priori radius estimate computes to the quotient `f x0 / γ₀`. -/
@[simp]
theorem aPrioriRadiusEstimate_eq_div {X : Type u} (f : X → ℝ) (γ₀ : ℝ) (x0 : X) :
    aPrioriRadiusEstimate f γ₀ x0 = f x0 / γ₀ := rfl

end
