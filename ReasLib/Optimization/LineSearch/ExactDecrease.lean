/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Optimization.LineSearch.StationaryPoint
import ReasLib.Optimization.LineSearch.ProfileDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Objective decrease under strong convexity

For a differentiable objective with an `η`-strongly monotone gradient, a
nonnegative step whose endpoint slope is nonpositive decreases the
objective by at least `(η / 2)` times the squared displacement norm.
The bound follows by integrating the directional derivative. It applies
to exact minimization on the nonnegative ray and, in particular, to
differentiable globally `η`-strongly convex objectives.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

open MeasureTheory
open scoped Gradient

namespace LineSearch

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

/-- Strong gradient monotonicity makes the directional gradient along a line monotone after
subtracting the linear term with slope `η * ‖dk‖ ^ 2`. -/
private lemma ray_gradient_inner_shifted_monotone
    (f : Point → ℝ) (xk dk : Point) (η : ℝ)
    (h_gradientStrongMonotone :
      ∀ x z : Point,
        inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2) :
    Monotone (fun t : ℝ ↦
      inner ℝ (∇ f (xk + t • dk)) dk - η * t * ‖dk‖ ^ 2) := by
  intro s t hst
  by_cases hEq : s = t
  · simp [hEq]
  have hlt : s < t := lt_of_le_of_ne hst hEq
  have hmono := h_gradientStrongMonotone (xk + t • dk) (xk + s • dk)
  have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsub_ray : (xk + t • dk) - (xk + s • dk) = (t - s) • dk := by
    calc
      (xk + t • dk) - (xk + s • dk) = xk + t • dk + -(xk + s • dk) := by
        simp [sub_eq_add_neg]
      _ = t • dk - s • dk := by abel
      _ = (t - s) • dk := by rw [sub_smul]
  have hrewrite_left :
      inner ℝ ((xk + t • dk) - (xk + s • dk))
        (∇ f (xk + t • dk) - ∇ f (xk + s • dk)) =
          (t - s) *
            (inner ℝ (∇ f (xk + t • dk)) dk -
              inner ℝ (∇ f (xk + s • dk)) dk) := by
    rw [hsub_ray, real_inner_smul_left, inner_sub_right, real_inner_comm dk (∇ f (xk + t • dk)),
      real_inner_comm dk (∇ f (xk + s • dk))]
  have hnorm_ray :
      ‖(xk + t • dk) - (xk + s • dk)‖ ^ 2 =
        (t - s) * ((t - s) * ‖dk‖ ^ 2) := by
    rw [hsub_ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg hts_nonneg, pow_two]
    ring
  have hrewrite_right :
      η * ‖(xk + t • dk) - (xk + s • dk)‖ ^ 2 =
        (t - s) * (η * (t - s) * ‖dk‖ ^ 2) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using congrArg (fun r : ℝ ↦ η * r) hnorm_ray
  rw [hrewrite_left, hrewrite_right] at hmono
  have hscaled :
      (t - s) * (η * (t - s) * ‖dk‖ ^ 2) ≤
        (t - s) *
          (inner ℝ (∇ f (xk + t • dk)) dk -
            inner ℝ (∇ f (xk + s • dk)) dk) := by
    linarith
  have hstep :
      η * (t - s) * ‖dk‖ ^ 2 ≤
        inner ℝ (∇ f (xk + t • dk)) dk -
          inner ℝ (∇ f (xk + s • dk)) dk :=
    le_of_mul_le_mul_left hscaled (sub_pos.mpr hlt)
  linarith

/-- Under strong gradient monotonicity, the directional gradient along a line is integrable
over the oriented interval from zero to the step. It is a sum of a monotone term and a linear term. -/
private lemma ray_gradient_inner_intervalIntegrable
    (f : Point → ℝ) (xk dk : Point) (αk η : ℝ)
    (h_gradientStrongMonotone :
      ∀ x z : Point,
        inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2) :
    IntervalIntegrable (fun t : ℝ ↦ inner ℝ (∇ f (xk + t • dk)) dk) MeasureTheory.volume 0 αk := by
  have hshift :
      IntervalIntegrable
        (fun t : ℝ ↦ inner ℝ (∇ f (xk + t • dk)) dk - η * t * ‖dk‖ ^ 2)
        MeasureTheory.volume 0 αk :=
    (ray_gradient_inner_shifted_monotone f xk dk η h_gradientStrongMonotone).intervalIntegrable
  have hlinear :
      IntervalIntegrable (fun t : ℝ ↦ η * t * ‖dk‖ ^ 2) MeasureTheory.volume 0 αk := by
    exact (by continuity : Continuous fun t : ℝ ↦ η * t * ‖dk‖ ^ 2).intervalIntegrable 0 αk
  simpa only [Pi.add_apply, sub_add_cancel] using hshift.add hlinear

/-- The oriented integral from zero to `αk` of `η * (αk - t) * ‖dk‖ ^ 2` equals half the
modulus times the squared displacement. -/
private lemma integral_affine_lineSearch_lowerBound
    (dk : Point) (αk η : ℝ) :
    ∫ t in 0..αk, η * (αk - t) * ‖dk‖ ^ 2 = (η / 2) * ‖αk • dk‖ ^ 2 := by
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ αk) MeasureTheory.volume 0 αk :=
    intervalIntegrable_const
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 αk :=
    continuous_id.intervalIntegrable 0 αk
  have hsub : ∫ t in 0..αk, (αk - t) = αk ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub hconst hid, intervalIntegral.integral_const]
    have hid' : ∫ t in 0..αk, t = αk ^ 2 / 2 := by
      have hderiv :
          ∀ t ∈ Set.uIcc (0 : ℝ) αk, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        intro t _
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hscaled := hpow.const_mul (1 / (2 : ℝ))
        have hcoef : 1 / (2 : ℝ) * (2 * t) = t := by ring
        have hfun : (fun s : ℝ ↦ s ^ 2 / 2) = (fun s : ℝ ↦ 1 / 2 * s ^ 2) := by
          funext s
          ring
        rw [hfun]
        simpa only [hcoef] using hscaled
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s ^ 2 / 2) hderiv hid
      simpa [pow_two] using hftc
    rw [hid']
    ring
  calc
    ∫ t in 0..αk, η * (αk - t) * ‖dk‖ ^ 2 =
        (η * ‖dk‖ ^ 2) * ∫ t in 0..αk, (αk - t) := by
          rw [show (fun t : ℝ ↦ η * (αk - t) * ‖dk‖ ^ 2) =
            fun t : ℝ ↦ (η * ‖dk‖ ^ 2) * (αk - t) by
              funext t
              ring, intervalIntegral.integral_const_mul]
    _ = (η * ‖dk‖ ^ 2) * (αk ^ 2 / 2) := by rw [hsub]
    _ = (η / 2) * ‖αk • dk‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : (|αk| * ‖dk‖) ^ 2 = αk ^ 2 * ‖dk‖ ^ 2 := by
        calc
          (|αk| * ‖dk‖) ^ 2 = |αk| ^ 2 * ‖dk‖ ^ 2 := by ring
          _ = αk ^ 2 * ‖dk‖ ^ 2 := by rw [sq_abs]
      rw [habs]
      ring

/-- An everywhere differentiable objective with globally `η`-strongly monotone gradient
decreases by at least `(η / 2) * ‖αk • dk‖ ^ 2` along a nonnegative step whose endpoint
directional derivative is nonpositive. -/
theorem decrease_of_endpointSlope_nonpos
    (f : Point → ℝ) (xk dk : Point) (αk η : ℝ)
    (hαk_nonneg : 0 ≤ αk)
    (h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x)
    (h_endpoint_nonpos : inner ℝ (∇ f (xk + αk • dk)) dk ≤ 0)
    (h_gradientStrongMonotone :
      ∀ x z : Point,
        inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2) :
    f xk - f (xk + αk • dk) ≥ (η / 2) * ‖αk • dk‖ ^ 2 := by
  have hψ_int :
      IntervalIntegrable (fun t : ℝ ↦ inner ℝ (∇ f (xk + t • dk)) dk) MeasureTheory.volume 0 αk :=
    ray_gradient_inner_intervalIntegrable f xk dk αk η h_gradientStrongMonotone
  have hnegψ_int :
      IntervalIntegrable (fun t : ℝ ↦ -inner ℝ (∇ f (xk + t • dk)) dk) MeasureTheory.volume 0 αk :=
    hψ_int.neg
  have hlower_int :
      IntervalIntegrable (fun t : ℝ ↦ η * (αk - t) * ‖dk‖ ^ 2) MeasureTheory.volume 0 αk := by
    exact (by continuity : Continuous fun t : ℝ ↦ η * (αk - t) * ‖dk‖ ^ 2).intervalIntegrable 0 αk
  -- Rewrite the decrease as the integral of the negative directional derivative.
  have hdecrease_eq :
      f xk - f (xk + αk • dk) =
        ∫ t in 0..αk, -inner ℝ (∇ f (xk + t • dk)) dk := by
    have hftc :
        ∫ t in 0..αk, inner ℝ (∇ f (xk + t • dk)) dk =
          f (xk + αk • dk) - f xk := by
      have hftc' :
          ∫ t in 0..αk, inner ℝ (∇ f (xk + t • dk)) dk =
            LineSearch.profile f xk dk αk - LineSearch.profile f xk dk 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := LineSearch.profile f xk dk) ?_ hψ_int
        intro t _
        have hDiff :
            DifferentiableAt ℝ (LineSearch.profile f xk dk) t := by
          have hray :
              DifferentiableAt ℝ (fun s : ℝ ↦ xk + s • dk) t := by
            simpa using ((differentiableAt_id' t).smul_const dk).const_add xk
          change DifferentiableAt ℝ (fun s : ℝ ↦ f (xk + s • dk)) t
          exact (h_hasGradient (xk + t • dk)).differentiableAt.comp t hray
        have hDerivEq :
            deriv (LineSearch.profile f xk dk) t =
              inner ℝ (∇ f (xk + t • dk)) dk :=
          (h_hasGradient (xk + t • dk)).deriv_lineSearchObjective_apply (x := xk) (d := dk) (t := t)
        simpa only [hDerivEq] using hDiff.hasDerivAt
      rw [profile_zero, profile_apply] at hftc'
      exact hftc'
    calc
      f xk - f (xk + αk • dk) = -(f (xk + αk • dk) - f xk) := by ring
      _ = -(∫ t in 0..αk, inner ℝ (∇ f (xk + t • dk)) dk) := by rw [hftc]
      _ = ∫ t in 0..αk, -inner ℝ (∇ f (xk + t • dk)) dk := by
        rw [intervalIntegral.integral_neg]
  -- Strong monotonicity along the ray bounds the negative directional derivative from below.
  have hpointwise :
      ∀ t ∈ Set.Icc 0 αk,
        η * (αk - t) * ‖dk‖ ^ 2 ≤ -inner ℝ (∇ f (xk + t • dk)) dk := by
    intro t ht
    have hmono := ray_gradient_inner_shifted_monotone f xk dk η h_gradientStrongMonotone ht.2
    linarith
  have hintegral_lower :
      ∫ t in 0..αk, η * (αk - t) * ‖dk‖ ^ 2 ≤
        ∫ t in 0..αk, -inner ℝ (∇ f (xk + t • dk)) dk :=
    intervalIntegral.integral_mono_on hαk_nonneg hlower_int hnegψ_int hpointwise
  calc
    f xk - f (xk + αk • dk) =
        ∫ t in 0..αk, -inner ℝ (∇ f (xk + t • dk)) dk := hdecrease_eq
    _ ≥ ∫ t in 0..αk, η * (αk - t) * ‖dk‖ ^ 2 := hintegral_lower
    _ = (η / 2) * ‖αk • dk‖ ^ 2 :=
      integral_affine_lineSearch_lowerBound dk αk η

/-- If `LineSearch.profile f xk dk` attains its minimum on the nonnegative ray at `αk`
and `f` has a gradient everywhere that is globally `η`-strongly monotone in the sense that
`inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖^2` for all `x, z`, then the
exact line-search decrease is bounded below by `(η / 2) * ‖αk • dk‖^2`. -/
theorem exact_decrease_of_gradientStrongMonotone
    (f : Point → ℝ) (xk dk : Point) (αk η : ℝ)
    (h_exactLineSearch : IsExactLineSearchStepOnNonnegativeRay f xk dk αk)
    (h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x)
    (h_gradientStrongMonotone :
      ∀ x z : Point,
        inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2) :
    f xk - f (xk + αk • dk) ≥ (η / 2) * ‖αk • dk‖ ^ 2 := by
  by_cases hαk_zero : αk = 0
  · -- The zero-step branch is exactly the trivial equality case.
    simp [hαk_zero]
  have hαk_nonneg : 0 ≤ αk := h_exactLineSearch.nonneg
  have hαk_pos : 0 < αk := lt_of_le_of_ne hαk_nonneg (by simpa [eq_comm] using hαk_zero)
  have hstationary :
      inner ℝ (∇ f (xk + αk • dk)) dk = 0 :=
    exactLineSearch_stationary_inner_eq_zero_of_pos f xk dk αk hαk_pos h_exactLineSearch
      h_hasGradient
  exact decrease_of_endpointSlope_nonpos f xk dk αk η hαk_nonneg h_hasGradient
    hstationary.le h_gradientStrongMonotone

/-- For an everywhere differentiable, globally `η`-strongly convex objective, exact
minimization on the nonnegative search ray decreases the objective by at least
`(η / 2) * ‖αk • dk‖ ^ 2`. -/
theorem exact_decrease_of_strongConvex
    (f : Point → ℝ) (xk dk : Point) (αk η : ℝ)
    (h_exactLineSearch : IsExactLineSearchStepOnNonnegativeRay f xk dk αk)
    (h_hasGradient : ∀ x : Point, HasGradientAt f (∇ f x) x)
    (hStrong : StrongConvexOn Set.univ η f) :
    f xk - f (xk + αk • dk) ≥ (η / 2) * ‖αk • dk‖ ^ 2 :=
  exact_decrease_of_gradientStrongMonotone
    f xk dk αk η h_exactLineSearch h_hasGradient
    (hStrong.gradientStrongMonotone_univ h_hasGradient)

end LineSearch
