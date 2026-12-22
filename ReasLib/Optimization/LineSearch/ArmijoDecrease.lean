/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.ArmijoBacktracking
public import ReasLib.Analysis.Convex.StrongConvex
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Analysis.Convex.HessianLowerBound
import ReasLib.Optimization.LineSearch.ExactDecrease
import ReasLib.Optimization.LineSearch.Taylor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative decrease for Armijo steps

For a globally twice continuously differentiable objective with strongly
monotone gradient of modulus `η` and Hessian bounds `0 < m < M`, an Armijo
step along a descent direction decreases the objective by at least
`ρ * η / (1 + Real.sqrt (M / m))` times the squared displacement, where
`0 < ρ < 1 / 2` is the Armijo coefficient. The same bound holds under
`η`-strong convexity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

open scoped Gradient
open InnerProductSpace

namespace LineSearch

variable {Point : Type} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

/-- A global lower Hessian bound gives a quadratic lower model at every real step along a
search ray of a twice continuously differentiable objective. -/
private lemma ray_taylor_lower_of_hessian
    (f : Point → ℝ) (m : ℝ)
    (hContDiff : ContDiff ℝ 2 f)
    (h_hessianLower :
      ∀ z y : Point, m * ‖y‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f z) ![y, y])
    (x d : Point) (α : ℝ) :
    f (x + α • d) ≥ f x + α * inner ℝ (∇ f x) d + (m / 2) * ‖α • d‖ ^ 2 := by
  have hbound (z y : Point) :
      m * ‖y‖ ^ 2 ≤ inner ℝ ((fderiv ℝ (∇ f) z) y) y := by
    rw [← hessian_def, hessian_apply_inner]
    exact h_hessianLower z y
  have hTaylor := ContDiff.first_order_of_hessian_lower_bound f m hContDiff hbound
    x (x + α • d)
  simpa only [add_sub_cancel_left, real_inner_smul_right] using hTaylor

/-- Armijo acceptance and the lower quadratic model rule out
negative steps along a descent direction. -/
private lemma armijo_step_nonneg_of_lower_model
    (f : Point → ℝ) (xk dk : Point) (αk ρ m : ℝ)
    (hm_pos : 0 < m)
    (hρ_lt_one : ρ < 1)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_armijo : armijoBacktrackingAccepts f ρ xk (∇ f xk) dk αk)
    (h_lowerTaylor :
      f (xk + αk • dk) ≥
        f xk + αk * inner ℝ (∇ f xk) dk + (m / 2) * ‖αk • dk‖ ^ 2) :
    0 ≤ αk := by
  by_contra hneg
  have hαk_neg : αk < 0 := lt_of_not_ge hneg
  have h_armijo' := (armijoBacktrackingAccepts_iff f ρ xk (∇ f xk) dk αk).mp h_armijo
  have hquad_nonneg : 0 ≤ (m / 2) * ‖αk • dk‖ ^ 2 := by
    positivity
  have hineq :
      (m / 2) * ‖αk • dk‖ ^ 2 ≤ (ρ - 1) * (αk * inner ℝ (∇ f xk) dk) := by
    linarith
  have hρm1_neg : ρ - 1 < 0 := by linarith
  have hprod_pos : 0 < αk * inner ℝ (∇ f xk) dk :=
    mul_pos_of_neg_of_neg hαk_neg h_descent
  have hrhs_neg : (ρ - 1) * (αk * inner ℝ (∇ f xk) dk) < 0 :=
    mul_neg_of_neg_of_pos hρm1_neg hprod_pos
  linarith

/-- A negative initial slope and positive endpoint slope force an interior stationary point
on the search ray by the intermediate value theorem. -/
private lemma exists_stationary_between_of_slope_sign
    (f : Point → ℝ) (xk dk : Point) (αk : ℝ)
    (hαk_pos : 0 < αk)
    (hContDiff : ContDiff ℝ 2 f)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_endpoint_pos : 0 < inner ℝ (∇ f (xk + αk • dk)) dk) :
    ∃ αStar ∈ Set.Ioo 0 αk, inner ℝ (∇ f (xk + αStar • dk)) dk = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (xk + t • dk)) dk
  -- The ray derivative is continuous because the bundled derivative of a `C²` function is.
  have hψ_eq :
      ψ = fun t : ℝ ↦ (fderiv ℝ f (xk + t • dk)) dk := by
    funext t
    simp [ψ, inner_gradient_left]
  have hψ_cont : Continuous ψ := by
    rw [hψ_eq]
    have hcont_apply :
        Continuous fun p : Point × Point ↦ (fderiv ℝ f p.1 : Point →L[ℝ] ℝ) p.2 :=
      hContDiff.continuous_fderiv_apply (by norm_num)
    have hpair :
        Continuous fun t : ℝ ↦ (xk + t • dk, dk) := by
      continuity
    exact hcont_apply.comp hpair
  have hzero_between : (0 : ℝ) ∈ Set.Ioo (ψ 0) (ψ αk) := by
    constructor
    · simpa [ψ] using h_descent
    · simpa [ψ] using h_endpoint_pos
  obtain ⟨αStar, hαStar_mem, hαStar_zero⟩ :=
    intermediate_value_Ioo hαk_pos.le hψ_cont.continuousOn hzero_between
  refine ⟨αStar, hαStar_mem, ?_⟩
  simpa [ψ] using hαStar_zero

omit [CompleteSpace Point] in
/-- The base point `xk` is the left endpoint when the ray
is recentered at the stationary point `xk + αStar • dk`. -/
private lemma stationary_ray_left
    (xk dk : Point) (αStar : ℝ) :
    xk = (xk + αStar • dk) + αStar • (-dk) := by
  -- Recenter the left endpoint at the stationary point without changing the geometry.
  calc
    xk = xk + αStar • (dk + -dk) := by simp
    _ = xk + (αStar • dk + αStar • (-dk)) := by rw [smul_add]
    _ = (xk + αStar • dk) + αStar • (-dk) := by abel

omit [CompleteSpace Point] in
/-- The accepted point `xk + αk • dk` is the right endpoint
when the ray is recentered at `xk + αStar • dk`. -/
private lemma stationary_ray_right
    (xk dk : Point) (αk αStar : ℝ) :
    xk + αk • dk = (xk + αStar • dk) + (αk - αStar) • dk := by
  -- Split the accepted step into the stationary offset plus the remaining displacement.
  symm
  calc
    (xk + αStar • dk) + (αk - αStar) • dk = xk + (αStar • dk + (αk - αStar) • dk) := by
      abel
    _ = xk + (αStar + (αk - αStar)) • dk := by rw [← add_smul]
    _ = xk + αk • dk := by ring_nf

/-- Expanding around the stationary ray point converts the
two-sided Hessian bounds into an upper bound at the base point and a lower bound at the
accepted point. -/
private lemma stationary_ray_quadratic_bounds
    (f : Point → ℝ) (xk dk : Point) (αk αStar m M : ℝ)
    (hContDiff : ContDiff ℝ 2 f)
    (_hαStar_mem : αStar ∈ Set.Icc 0 αk)
    (h_stationary : inner ℝ (∇ f (xk + αStar • dk)) dk = 0)
    (h_hessianBounds :
      ∀ x y : Point,
        m * ‖y‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![y, y] ∧
          (iteratedFDeriv ℝ 2 f x) ![y, y] ≤ M * ‖y‖ ^ 2) :
    f xk - f (xk + αStar • dk) ≤ (M / 2) * ‖αStar • dk‖ ^ 2 ∧
      (m / 2) * ‖(αk - αStar) • dk‖ ^ 2 ≤
        f (xk + αk • dk) - f (xk + αStar • dk) := by
  let xStar : Point := xk + αStar • dk
  have h_stationary_xStar : inner ℝ (∇ f xStar) dk = 0 := by
    simpa [xStar] using h_stationary
  have h_stationary_neg : inner ℝ (∇ f xStar) (-dk) = 0 := by
    simpa [xStar, inner_neg_right] using h_stationary
  have h_leftEndpoint : xk = xStar + αStar • (-dk) := by
    simp [xStar]
  have h_rightEndpoint : xk + αk • dk = xStar + (αk - αStar) • dk := by
    simpa [xStar] using stationary_ray_right xk dk αk αStar
  have h_upperTaylor :=
    ray_taylor_upper_of_hessian
      f M hContDiff (fun x y ↦ (h_hessianBounds x y).2) xStar (-dk) αStar
  have h_lowerTaylor :=
    ray_taylor_lower_of_hessian
      f m hContDiff (fun x y ↦ (h_hessianBounds x y).1) xStar dk (αk - αStar)
  -- Apply the upper Taylor model to the recentered left endpoint and kill the linear term
  -- by the stationarity equation.
  have h_upperAux :
      f xk ≤ f xStar + (M / 2) * ‖αStar • dk‖ ^ 2 := by
    have h_upperAux0 :
        f xk ≤
          f xStar + αStar * inner ℝ (∇ f xStar) (-dk) +
            (M / 2) * ‖αStar • (-dk)‖ ^ 2 := by
      rwa [← h_leftEndpoint] at h_upperTaylor
    simpa [h_stationary_neg, smul_neg] using h_upperAux0
  have h_upper :
      f xk - f xStar ≤ (M / 2) * ‖αStar • dk‖ ^ 2 := by
    linarith
  -- Apply the lower Taylor model to the recentered right endpoint and again use stationarity
  -- to remove the first-order term.
  have h_lowerAux :
      f (xk + αk • dk) ≥
        f xStar + (m / 2) * ‖(αk - αStar) • dk‖ ^ 2 := by
    have h_lowerAux0 :
        f (xk + αk • dk) ≥
          f xStar + (αk - αStar) * inner ℝ (∇ f xStar) dk +
            (m / 2) * ‖(αk - αStar) • dk‖ ^ 2 := by
      rwa [← h_rightEndpoint] at h_lowerTaylor
    simpa [h_stationary_xStar] using h_lowerAux0
  have h_lower :
      (m / 2) * ‖(αk - αStar) • dk‖ ^ 2 ≤
        f (xk + αk • dk) - f xStar := by
    linarith
  exact ⟨by simpa [xStar] using h_upper, by simpa [xStar] using h_lower⟩

omit [CompleteSpace Point] in
/-- Once the common nonzero direction norm is cancelled, the
strict quadratic comparison along the ray becomes a scalar square comparison in `αk` and `αStar`.
-/
private lemma stationary_ray_square_comparison
    (dk : Point) (αk αStar m M : ℝ)
    (hdk_ne : dk ≠ 0)
    (hαStar_nonneg : 0 ≤ αStar)
    (hαStar_le : αStar ≤ αk)
    (h_normSq :
      (m / 2) * ‖(αk - αStar) • dk‖ ^ 2 < (M / 2) * ‖αStar • dk‖ ^ 2) :
    m * (αk - αStar) ^ 2 < M * αStar ^ 2 := by
  have hαdiff_nonneg : 0 ≤ αk - αStar := sub_nonneg.mpr hαStar_le
  have hdk_norm_sq_pos : 0 < ‖dk‖ ^ 2 := pow_pos (norm_pos_iff.mpr hdk_ne) 2
  -- Rewrite both norms as scalar factors times the same strictly positive `‖dk‖ ^ 2`.
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαdiff_nonneg,
    abs_of_nonneg hαStar_nonneg] at h_normSq
  have hscaled :
      (m * (αk - αStar) ^ 2) * ‖dk‖ ^ 2 < (M * αStar ^ 2) * ‖dk‖ ^ 2 := by
    calc
      _ = 2 * ((m / 2) * ((αk - αStar) * ‖dk‖) ^ 2) := by ring
      _ < 2 * ((M / 2) * (αStar * ‖dk‖) ^ 2) :=
        mul_lt_mul_of_pos_left h_normSq (by norm_num)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right hscaled hdk_norm_sq_pos.le

/-- The scalar square comparison on the stationary and
accepted steps yields the condition-number control `αk ≤ (1 + √(M / m)) αStar`. -/
private lemma stationary_ray_step_bound
    (αk αStar m M : ℝ)
    (hm_pos : 0 < m)
    (hαStar_pos : 0 < αStar)
    (hαStar_lt : αStar < αk)
    (h_squareComparison : m * (αk - αStar) ^ 2 < M * αStar ^ 2) :
    αk ≤ (1 + Real.sqrt (M / m)) * αStar := by
  have hαdiff_pos : 0 < αk - αStar := sub_pos.mpr hαStar_lt
  have hleft_pos : 0 < m * (αk - αStar) ^ 2 :=
    mul_pos hm_pos (pow_pos hαdiff_pos 2)
  have hright_pos : 0 < M * αStar ^ 2 := hleft_pos.trans h_squareComparison
  have hM_pos : 0 < M := pos_of_mul_pos_left hright_pos (sq_nonneg αStar)
  have hratio_nonneg : 0 ≤ M / m := by positivity
  have hdivComparison : (αk - αStar) ^ 2 < (M / m) * αStar ^ 2 := by
    have htmp : (αk - αStar) ^ 2 < (M * αStar ^ 2) / m := by
      exact (lt_div_iff₀ hm_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using h_squareComparison)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using htmp
  have hsqrtSquare :
      (Real.sqrt (M / m) * αStar) ^ 2 = (M / m) * αStar ^ 2 := by
    calc
      (Real.sqrt (M / m) * αStar) ^ 2 = (Real.sqrt (M / m)) ^ 2 * αStar ^ 2 := by ring
      _ = (M / m) * αStar ^ 2 := by rw [Real.sq_sqrt hratio_nonneg]
  have hsquare_lt :
      (αk - αStar) ^ 2 < (Real.sqrt (M / m) * αStar) ^ 2 := by
    rw [hsqrtSquare]
    exact hdivComparison
  -- Both sides are nonnegative, so the strict square comparison collapses to a linear one.
  have hlinear_lt : αk - αStar < Real.sqrt (M / m) * αStar := by
    have hsqrt_mul_nonneg : 0 ≤ Real.sqrt (M / m) * αStar := by
      positivity
    nlinarith
  nlinarith

/-- For a globally `C²` objective with `η`-strongly monotone gradient (`η > 0`) and
Hessian quadratic-form bounds `0 < m < M`, a step `αk` along a strict descent direction
`dk` satisfying the Armijo test with `0 < ρ < 1 / 2` decreases the objective by at least
`(ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2`. -/
theorem armijo_decrease_of_gradientStrongMonotone
    (f : Point → ℝ) (xk dk : Point) (αk ρ η m M : ℝ)
    (hρ_pos : 0 < ρ)
    (hρ_lt_half : ρ < (1 / 2 : ℝ))
    (hη_pos : 0 < η)
    (hm_pos : 0 < m)
    (hm_lt_M : m < M)
    (hContDiff : ContDiff ℝ 2 f)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_armijo :
      armijoBacktrackingAccepts f ρ xk (∇ f xk) dk αk)
    (h_gradientStrongMonotone :
      ∀ y z : Point,
        inner ℝ (y - z) (∇ f y - ∇ f z) ≥ η * ‖y - z‖ ^ 2)
    (h_hessianBounds :
      ∀ x y : Point,
        m * ‖y‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![y, y] ∧
          (iteratedFDeriv ℝ 2 f x) ![y, y] ≤ M * ‖y‖ ^ 2) :
    f xk - f (xk + αk • dk) ≥
      (ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2 := by
  have hρ_lt_one : ρ < 1 := by linarith
  have hContDiff1 : ContDiff ℝ 1 f := hContDiff.of_le (by norm_num)
  have h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x := fun x ↦
    (hContDiff1.contDiffAt.differentiableAt_one).hasGradientAt
  have h_lowerTaylor :
      f (xk + αk • dk) ≥
        f xk + αk * inner ℝ (∇ f xk) dk + (m / 2) * ‖αk • dk‖ ^ 2 :=
    ray_taylor_lower_of_hessian
      f m hContDiff (fun x y ↦ (h_hessianBounds x y).1) xk dk αk
  have hαk_nonneg :
      0 ≤ αk :=
    armijo_step_nonneg_of_lower_model
      f xk dk αk ρ m hm_pos hρ_lt_one h_descent h_armijo h_lowerTaylor
  by_cases hαk_zero : αk = 0
  · -- The zero-step branch is the trivial equality case.
    simp [hαk_zero]
  have hαk_pos : 0 < αk := lt_of_le_of_ne hαk_nonneg (by simpa [eq_comm] using hαk_zero)
  by_cases h_endpoint_nonpos : inner ℝ (∇ f (xk + αk • dk)) dk ≤ 0
  · -- The nonpositive-endpoint branch is exactly the already-proved half-`η` estimate.
    have hhalfDecrease :
        (η / 2) * ‖αk • dk‖ ^ 2 ≤ f xk - f (xk + αk • dk) := by
      simpa using
        decrease_of_endpointSlope_nonpos
          f xk dk αk η hαk_nonneg h_hasGradient h_endpoint_nonpos h_gradientStrongMonotone
    have hden_ge_one : 1 ≤ 1 + Real.sqrt (M / m) := by
      nlinarith [Real.sqrt_nonneg (M / m)]
    have hcoeff_nonneg : 0 ≤ ρ * η := by positivity
    have hcoeff_div_le :
        ρ * η / (1 + Real.sqrt (M / m)) ≤ ρ * η := by
      exact div_le_self hcoeff_nonneg hden_ge_one
    have hcoeff_le_half :
        ρ * η ≤ η / 2 := by
      nlinarith
    have hcoeff_step :
        (ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2 ≤
          (η / 2) * ‖αk • dk‖ ^ 2 := by
      exact
        mul_le_mul_of_nonneg_right
          (le_trans hcoeff_div_le hcoeff_le_half)
          (sq_nonneg ‖αk • dk‖)
    exact le_trans hcoeff_step hhalfDecrease
  · -- Recenter at the interior stationary point to compare the two steps.
    have h_endpoint_pos : 0 < inner ℝ (∇ f (xk + αk • dk)) dk := lt_of_not_ge h_endpoint_nonpos
    obtain ⟨αStar, hαStar_mem, h_stationary⟩ :=
      exists_stationary_between_of_slope_sign
        f xk dk αk hαk_pos hContDiff h_descent h_endpoint_pos
    obtain ⟨h_upper, h_lower⟩ :=
      stationary_ray_quadratic_bounds
        f xk dk αk αStar m M hContDiff
        ⟨hαStar_mem.1.le, hαStar_mem.2.le⟩ h_stationary h_hessianBounds
    have h_armijo' :=
      (armijoBacktrackingAccepts_iff f ρ xk (∇ f xk) dk αk).mp h_armijo
    have h_strictDescent : f (xk + αk • dk) < f xk := by
      have hprod_neg : ρ * αk * inner ℝ (∇ f xk) dk < 0 := by
        exact mul_neg_of_pos_of_neg (mul_pos hρ_pos hαk_pos) h_descent
      have h_rhs_lt : f xk + ρ * αk * inner ℝ (∇ f xk) dk < f xk := by
        linarith
      exact lt_of_le_of_lt h_armijo' h_rhs_lt
    have h_gap_lt :
        f (xk + αk • dk) - f (xk + αStar • dk) <
          f xk - f (xk + αStar • dk) := by
      linarith
    have h_normSq_lt :
        (m / 2) * ‖(αk - αStar) • dk‖ ^ 2 < (M / 2) * ‖αStar • dk‖ ^ 2 := by
      linarith
    have hdk_ne : dk ≠ 0 := by
      intro hdk_zero
      subst hdk_zero
      simp at h_descent
    have h_squareComparison :
        m * (αk - αStar) ^ 2 < M * αStar ^ 2 :=
      stationary_ray_square_comparison
        dk αk αStar m M hdk_ne hαStar_mem.1.le hαStar_mem.2.le h_normSq_lt
    have h_conditionNumber :
        αk ≤ (1 + Real.sqrt (M / m)) * αStar :=
      stationary_ray_step_bound
        αk αStar m M hm_pos hαStar_mem.1 hαStar_mem.2 h_squareComparison
    have hmono := h_gradientStrongMonotone (xk + αStar • dk) xk
    have hsub_ray : (xk + αStar • dk) - xk = αStar • dk := by
      abel
    have hmono_left :
        inner ℝ ((xk + αStar • dk) - xk)
          (∇ f (xk + αStar • dk) - ∇ f xk) =
            αStar * (-inner ℝ (∇ f xk) dk) := by
      calc
        inner ℝ ((xk + αStar • dk) - xk)
            (∇ f (xk + αStar • dk) - ∇ f xk) =
            αStar * inner ℝ dk (∇ f (xk + αStar • dk) - ∇ f xk) := by
              rw [hsub_ray, real_inner_smul_left]
        _ = αStar * (inner ℝ dk (∇ f (xk + αStar • dk)) - inner ℝ dk (∇ f xk)) := by
              rw [inner_sub_right]
        _ = αStar * (inner ℝ (∇ f (xk + αStar • dk)) dk - inner ℝ (∇ f xk) dk) := by
              rw [real_inner_comm dk (∇ f (xk + αStar • dk)), real_inner_comm dk (∇ f xk)]
        _ = αStar * (-inner ℝ (∇ f xk) dk) := by
              rw [h_stationary, zero_sub]
    have hmono_right :
        η * ‖(xk + αStar • dk) - xk‖ ^ 2 =
          αStar * (η * αStar * ‖dk‖ ^ 2) := by
      rw [hsub_ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg hαStar_mem.1.le, pow_two]
      ring
    rw [hmono_left, hmono_right] at hmono
    have hgradient_lowerScaled :
        αStar * (η * αStar * ‖dk‖ ^ 2) ≤ αStar * (-inner ℝ (∇ f xk) dk) := by
      linarith
    have hgradient_lower :
        η * αStar * ‖dk‖ ^ 2 ≤ -inner ℝ (∇ f xk) dk :=
      le_of_mul_le_mul_left hgradient_lowerScaled hαStar_mem.1
    have harmijoDecrease :
        ρ * αk * (-inner ℝ (∇ f xk) dk) ≤
          f xk - f (xk + αk • dk) := by
      linarith
    have hραk_nonneg : 0 ≤ ρ * αk := by
      positivity
    have hscaledGradient0 :
        ρ * αk * (η * αStar * ‖dk‖ ^ 2) ≤
          ρ * αk * (-inner ℝ (∇ f xk) dk) :=
      mul_le_mul_of_nonneg_left hgradient_lower hραk_nonneg
    have hscaledGradient :
        ρ * η * (αk * αStar * ‖dk‖ ^ 2) ≤
          ρ * αk * (-inner ℝ (∇ f xk) dk) := by
      convert hscaledGradient0 using 1
      ring
    have hdecrease_ge_core :
        ρ * η * (αk * αStar * ‖dk‖ ^ 2) ≤ f xk - f (xk + αk • dk) := by
      linarith
    set C : ℝ := 1 + Real.sqrt (M / m)
    have hC_pos : 0 < C := by
      dsimp [C]
      positivity
    have hα_div_le : αk / C ≤ αStar := by
      exact (div_le_iff₀ hC_pos).2 (by simpa [C, mul_comm, mul_left_comm, mul_assoc] using h_conditionNumber)
    have hαsq_div_le : αk * (αk / C) ≤ αk * αStar := by
      exact mul_le_mul_of_nonneg_left hα_div_le hαk_pos.le
    have hnorm_sq :
        ‖αk • dk‖ ^ 2 = αk ^ 2 * ‖dk‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαk_nonneg, pow_two]
      ring
    have hfactor_nonneg : 0 ≤ ρ * η * ‖dk‖ ^ 2 := by
      positivity
    have htransport0 :
        (ρ * η * ‖dk‖ ^ 2) * (αk * (αk / C)) ≤
          (ρ * η * ‖dk‖ ^ 2) * (αk * αStar) :=
      mul_le_mul_of_nonneg_left hαsq_div_le hfactor_nonneg
    have htransport :
        (ρ * η / C) * ‖αk • dk‖ ^ 2 ≤
          ρ * η * (αk * αStar * ‖dk‖ ^ 2) := by
      rw [hnorm_sq]
      convert htransport0 using 1 <;> ring
    exact le_trans htransport hdecrease_ge_core

/-- For a globally `C²`, `η`-strongly convex objective (`η > 0`) with Hessian quadratic-form
bounds `0 < m < M`, a step `αk` along a strict descent direction `dk` satisfying the Armijo
test with `0 < ρ < 1 / 2` decreases the objective by at least
`(ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2`. -/
theorem armijo_decrease_of_strongConvex
    (f : Point → ℝ) (xk dk : Point) (αk ρ η m M : ℝ)
    (hρ_pos : 0 < ρ)
    (hρ_lt_half : ρ < (1 / 2 : ℝ))
    (hη_pos : 0 < η)
    (hm_pos : 0 < m)
    (hm_lt_M : m < M)
    (hContDiff : ContDiff ℝ 2 f)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_armijo :
      armijoBacktrackingAccepts f ρ xk (∇ f xk) dk αk)
    (hStrong : StrongConvexOn Set.univ η f)
    (h_hessianBounds :
      ∀ x y : Point,
        m * ‖y‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![y, y] ∧
          (iteratedFDeriv ℝ 2 f x) ![y, y] ≤ M * ‖y‖ ^ 2) :
    f xk - f (xk + αk • dk) ≥
      (ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2 := by
  have hContDiff1 : ContDiff ℝ 1 f := hContDiff.of_le (by norm_num)
  have h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x := fun x ↦
    (hContDiff1.contDiffAt.differentiableAt_one).hasGradientAt
  exact
    armijo_decrease_of_gradientStrongMonotone
      f xk dk αk ρ η m M hρ_pos hρ_lt_half hη_pos hm_pos hm_lt_M hContDiff h_descent
      h_armijo (hStrong.gradientStrongMonotone_univ h_hasGradient) h_hessianBounds

end LineSearch
