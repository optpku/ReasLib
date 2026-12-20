/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import ReasLib.Optimization.LineSearch.Profile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Calculus.LineMap
import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Optimization.LineSearch.ProfileDeriv

/-!
# Taylor expansion along a search line

For a twice continuously differentiable objective on an open neighborhood
of the step segment, the line profile has a Taylor expansion with a
gradient pairing as its linear term. The remainder integrates the Hessian
quadratic form along the segment with weight one minus the segment parameter.
A global Hessian upper bound gives a quadratic upper bound on the objective
change for every real step length.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

open Filter InnerProductSpace
open scoped Gradient ENNReal

namespace LineSearch

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

/-- If `f` is twice continuously differentiable on a set containing the traced segment, the
profile in direction `α • d` is twice continuously differentiable on the closed unit interval. -/
theorem contDiffOn_scaledProfile
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α : ℝ)
    (h_segment : segment ℝ x (x + α • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    ContDiffOn ℝ 2 (profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) := by
  have hprofile : (fun t : ℝ ↦ f (AffineMap.lineMap x (x + α • d) t)) =
      profile f x (α • d) := by
    funext t
    rw [profile_apply, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  rw [← hprofile]
  exact segmentPullbackContDiffOn hC2 h_segment

variable [CompleteSpace Point]

/-- For a twice continuously differentiable objective on an open set containing the traced
segment, the first within derivative of the scaled profile at zero is the gradient paired with
`d` and multiplied by `α`. -/
theorem iteratedDerivWithin_one_scaledProfile_zero
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α : ℝ)
    (hD : IsOpen D)
    (h_segment : segment ℝ x (x + α • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    iteratedDerivWithin 1 (profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) 0 =
      α * inner ℝ (∇ f x) d := by
  have hprofile : (fun t : ℝ ↦ f (AffineMap.lineMap x (x + α • d) t)) =
      profile f x (α • d) := by
    funext t
    rw [profile_apply, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  rw [iteratedDerivWithin_one, ← hprofile, segmentPullbackDerivWithinZero hD hC2 h_segment,
    add_sub_cancel_left, inner_smul_right]

/-- For a twice continuously differentiable objective on an open set containing the traced
segment, the second within derivative of the scaled profile at any point of the closed unit
interval is the Hessian quadratic form in direction `d` at the traced point, scaled by `α²`. -/
theorem iteratedDerivWithin_two_scaledProfile
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α t : ℝ)
    (hD : IsOpen D)
    (h_segment : segment ℝ x (x + α • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    iteratedDerivWithin 2 (profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) t =
      α ^ (2 : ℕ) * inner ℝ d ((fderiv ℝ (∇ f) (x + t • (α • d))) d) := by
  let γ : ℝ → Point := fun s ↦ x + s • (α • d)
  have hline (s : ℝ) : AffineMap.lineMap x (x + α • d) s = γ s := by
    change _ = x + s • (α • d)
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hz : γ t ∈ D := AffineMap.mapsTo_unitInterval_add_smul x d α h_segment ht
  have hf : ContDiffAt ℝ 2 f (γ t) := hC2.contDiffAt (hD.mem_nhds hz)
  have hγ : ContDiff ℝ 2 γ := AffineMap.contDiff_add_smul x d α
  have hprofile : ContDiffAt ℝ 2 (profile f x (α • d)) t := hf.comp t hγ.contDiffAt
  have heventually : deriv (profile f x (α • d)) =ᶠ[nhds t]
      fun s ↦ inner ℝ (∇ f (γ s)) (α • d) := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (hD.mem_nhds hz)] with s hs
    exact deriv_lineSearchObjective_apply f x (α • d) s
      ((hC2.contDiffAt (hD.mem_nhds hs)).differentiableAt (by norm_num))
  have hpair : HasDerivAt (fun s ↦ inner ℝ (∇ f (γ s)) (α • d))
      (inner ℝ ((fderiv ℝ (∇ f) (γ t)) (α • d)) (α • d)) t := by
    have hfline : ContDiffAt ℝ 2 f (AffineMap.lineMap x (x + α • d) t) := by
      rw [hline]
      exact hf
    simpa only [hline, hessian_def, add_sub_cancel_left] using
      (hasDerivAt_inner_gradient_lineMap f hfline)
  have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc_zero_one
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hprofile ht, iteratedDeriv_succ,
    iteratedDeriv_one, (hpair.congr_of_eventuallyEq heventually).deriv,
    ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right]
  simp [γ, pow_two, mul_assoc, real_inner_comm]

omit [CompleteSpace Point] in
/-- Evaluating the profile in direction `α • d` at one equals evaluating the profile in
direction `d` at step `α`. -/
theorem profile_smul_direction_one
    (f : Point → ℝ) (x d : Point) (α : ℝ) :
    profile f x (α • d) 1 = profile f x d α := by
  simp only [profile_apply, one_smul]

/-- A line-search profile has an exact second-order Taylor expansion when the objective is
twice continuously differentiable on an open set containing the segment from `x` to
`x + α • d`. The linear coefficient is the gradient pairing with `d`, and the remainder
is `α²` times the integral of the Hessian quadratic form along the segment with weight
`1 - t`. -/
theorem profile_eq_taylor_integral
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α : ℝ)
    (hD : IsOpen D)
    (h_segment : segment ℝ x (x + α • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    profile f x d α =
      f x + α * inner ℝ (∇ f x) d +
        α ^ (2 : ℕ) * ∫ t in 0..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) := by
  let φ := profile f x (α • d)
  have hφ : ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) :=
    contDiffOn_scaledProfile f x d α h_segment hC2
  have hTaylor := taylor_integral_remainder (f := φ) (x₀ := 0) (x := 1) (n := 1) hφ
  have hIntegral :
      ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ)) •
            iteratedDerivWithin 2 φ (Set.uIcc (0 : ℝ) 1) t =
        α ^ (2 : ℕ) * ∫ t in (0 : ℝ)..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + t • (α • d))) d) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change _ • iteratedDerivWithin 2 (profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) t = _
    rw [iteratedDerivWithin_two_scaledProfile f x d α t hD h_segment hC2 ht]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul]
    ring
  rw [hIntegral, taylorWithinEval_succ, taylor_within_zero_eval] at hTaylor
  change φ 1 - (φ 0 + _ • iteratedDerivWithin 1 (profile f x (α • d))
    (Set.uIcc (0 : ℝ) 1) 0) = _ at hTaylor
  rw [iteratedDerivWithin_one_scaledProfile_zero f x d α hD h_segment hC2] at hTaylor
  norm_num only [one_smul] at hTaylor
  rw [← profile_smul_direction_one f x d α]
  simpa only [φ, profile_zero, smul_smul, add_comm, add_left_comm, add_assoc] using
    (sub_eq_iff_eq_add.mp hTaylor)

/-- The weight `1 - t` integrates to `1 / 2` on `[0, 1]`. -/
private lemma unitIntervalIntegral_one_sub_eq_half :
    ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  -- Split the affine weight into its constant and identity parts.
  rw [intervalIntegral.integral_sub hconst hid, intervalIntegral.integral_const, integral_id]
  norm_num

/-- For a twice continuously differentiable objective with global Hessian upper bound
`M * ‖y‖ ^ 2` in every direction `y`, the Taylor remainder at `x + α • d` is at most
`(M / 2) * ‖α • d‖ ^ 2` for every real step `α`. -/
theorem ray_taylor_upper_of_hessian
    (f : Point → ℝ) (M : ℝ)
    (hContDiff : ContDiff ℝ 2 f)
    (h_hessianUpper :
      ∀ z y : Point, (iteratedFDeriv ℝ 2 f z) ![y, y] ≤ M * ‖y‖ ^ 2)
    (x d : Point) (α : ℝ) :
    f (x + α • d) ≤ f x + α * inner ℝ (∇ f x) d + (M / 2) * ‖α • d‖ ^ 2 := by
  have hTaylor :=
    LineSearch.profile_eq_taylor_integral
      (D := Set.univ) f x d α isOpen_univ (by simp) hContDiff.contDiffOn
  have hGradC1 : ContDiff ℝ 1 (∇ f) := by
    apply ContDiff.gradient_succ (n := 1)
    simpa only [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide] using hContDiff
  have hquad_int :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d))
        MeasureTheory.volume 0 1 := by
    have hcont_apply :
        Continuous fun p : Point × Point ↦ (fderiv ℝ (∇ f) p.1 : Point →L[ℝ] Point) p.2 :=
      hGradC1.continuous_fderiv_apply (by norm_num)
    have hpair : Continuous fun t : ℝ ↦ (x + (t * α) • d, d) := by
      continuity
    have hcore :
        Continuous fun t : ℝ ↦ inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) :=
      continuous_const.inner (hcont_apply.comp hpair)
    exact ((continuous_const.sub continuous_id).mul hcore).intervalIntegrable 0 1
  have hupper_int :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (M * ‖d‖ ^ 2)) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hpointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) ≤
          (1 - t) * (M * ‖d‖ ^ 2) := by
    intro t ht
    have ht_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hbound := h_hessianUpper (x + (t * α) • d) d
    have hbound' :
        inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) ≤ M * ‖d‖ ^ 2 := by
      rw [real_inner_comm, ← hessian_def, hessian_apply_inner]
      exact hbound
    exact mul_le_mul_of_nonneg_left hbound' ht_nonneg
  have hmono :
      ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hquad_int hupper_int hpointwise
  have hweight_eval :
      ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ 2) = (M / 2) * ‖d‖ ^ 2 := by
    -- Pull the constant quadratic term out of the unit-interval weight integral.
    rw [intervalIntegral.integral_mul_const, unitIntervalIntegral_one_sub_eq_half]
    ring
  have hscaled :
      α ^ (2 : ℕ) * ((M / 2) * ‖d‖ ^ 2) = (M / 2) * ‖α • d‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : α ^ (2 : ℕ) * ‖d‖ ^ 2 = (|α| * ‖d‖) ^ (2 : ℕ) := by
      calc
        α ^ (2 : ℕ) * ‖d‖ ^ 2 = |α| ^ (2 : ℕ) * ‖d‖ ^ 2 := by rw [← sq_abs α]
        _ = (|α| * ‖d‖) ^ (2 : ℕ) := by ring
    rw [show α ^ (2 : ℕ) * ((M / 2) * ‖d‖ ^ 2) = (M / 2) * (α ^ (2 : ℕ) * ‖d‖ ^ 2) by ring,
      habs]
  -- Compare the Taylor remainder integral against the constant upper quadratic bound.
  calc
    f (x + α • d)
        = f x + α * inner ℝ (∇ f x) d +
            α ^ (2 : ℕ) *
              ∫ t in (0 : ℝ)..1,
                (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) := by
          simpa [LineSearch.profile_apply] using hTaylor
    _ ≤ f x + α * inner ℝ (∇ f x) d +
          α ^ (2 : ℕ) * ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ 2) := by
          have hscaled_mono :
              α ^ (2 : ℕ) *
                  ∫ t in (0 : ℝ)..1,
                    (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d) ≤
                α ^ (2 : ℕ) * ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmono (sq_nonneg α)
          linarith
    _ = f x + α * inner ℝ (∇ f x) d + (M / 2) * ‖α • d‖ ^ 2 := by
          rw [hweight_eval, hscaled]

end LineSearch
