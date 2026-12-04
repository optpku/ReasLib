/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/
module

public import ReasLib.Optimization.LineSearch.DescentDirection
public import ReasLib.Optimization.LineSearch.GradientAngle
public import ReasLib.Optimization.LineSearch.Step
import ReasLib.Optimization.LineSearch.Taylor
import ReasLib.Optimization.LineSearch.ProfileDeriv
import ReasLib.Analysis.Calculus.Deriv.SecondDerivativeBound
import ReasLib.Analysis.Calculus.LineMap
import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact line-search decrease under Hessian bounds

An upper Hessian bound gives a quadratic upper model along the step segment.
For an exact step in a descent direction, this yields a decrease of at least
the squared gradient norm times the squared cosine of the angle with the
negative gradient, divided by twice the Hessian bound. A uniform margin
below a right angle gives a local decrease bound in terms of the squared
sine of that margin.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

open Filter InnerProductSpace
open scoped Gradient

namespace LineSearch

section Segment

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma scaledStep_mem_segment
    (xk dk : E) {αk α t : ℝ}
    (hαk : 0 < αk)
    (hα_nonneg : 0 ≤ α)
    (hα_le : α ≤ αk)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    xk + (t * α) • dk ∈ segment ℝ xk (xk + αk • dk) := by
  rw [segment_eq_image_lineMap]
  refine ⟨(t * α) / αk, ?_, ?_⟩
  · constructor
    · exact div_nonneg (mul_nonneg ht.1 hα_nonneg) hαk.le
    · refine (div_le_one hαk).2 ?_
      nlinarith [ht.2, hα_le]
  · have hmul : ((t * α) / αk) * αk = t * α := by
      field_simp [hαk.ne']
    calc
      AffineMap.lineMap xk (xk + αk • dk) ((t * α) / αk)
          = xk + ((t * α) / αk) • ((xk + αk • dk) - xk) := by
            simp [AffineMap.lineMap_apply_module, sub_eq_add_neg, add_smul, smul_add,
              add_assoc, add_left_comm, add_comm]
      _ = xk + ((t * α) / αk) • (αk • dk) := by simp
      _ = xk + (((t * α) / αk) * αk) • dk := by rw [smul_smul]
      _ = xk + (t * α) • dk := by rw [hmul]

/-- A shorter nonnegative step in the same direction traces a subset of the longer segment. -/
theorem segment_subset_of_step_le
    (xk dk : E) {αk α : ℝ}
    (hαk : 0 < αk)
    (hα_nonneg : 0 ≤ α)
    (hα_le : α ≤ αk) :
    segment ℝ xk (xk + α • dk) ⊆ segment ℝ xk (xk + αk • dk) := by
  -- Reparameterize any point on the shorter segment by the longer search segment.
  intro z hz
  rw [segment_eq_image' ℝ xk (xk + α • dk)] at hz
  rcases hz with ⟨t, ht, rfl⟩
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, smul_smul, mul_comm,
    mul_left_comm, mul_assoc] using
    scaledStep_mem_segment xk dk hαk hα_nonneg hα_le ht

end Segment

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

/-- An exact minimizer on the nonnegative ray takes a positive step in a descent direction. -/
theorem step_pos_of_descent
    (f : Point → ℝ) (xk dk : Point) (αk : ℝ)
    (h_descent : IsDescentDirectionAt f xk dk)
    (h_exactLineSearch : IsExactLineSearchStepOnNonnegativeRay f xk dk αk) :
    0 < αk := by
  -- Use the strict local decrease supplied by the descent direction to rule out the endpoint `0`.
  rcases h_descent.exists_localDecrease_lineSearchObjective with ⟨δ, hδ, hDecrease⟩
  by_contra hαk
  have hαk_eq_zero : αk = 0 := by
    linarith [h_exactLineSearch.nonneg]
  have hδhalf_nonneg : 0 ≤ δ / 2 := by positivity
  have hExactAtHalf :
      LineSearch.profile f xk dk αk ≤ LineSearch.profile f xk dk (δ / 2) :=
    h_exactLineSearch.optimal hδhalf_nonneg
  have hStrictAtHalf :
      LineSearch.profile f xk dk (δ / 2) < LineSearch.profile f xk dk 0 := by
    refine hDecrease (δ / 2) ?_ ?_
    · positivity
    · linarith
  rw [hαk_eq_zero] at hExactAtHalf
  linarith

open AffineMap in
private lemma iteratedDeriv_two_scaledProfile_le
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α M : ℝ)
    (hD : IsOpen D) (hseg : segment ℝ x (x + α • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) (hbound : ∀ z ∈ D, ‖fderiv ℝ (∇ f) z‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    iteratedDeriv 2 (profile f x (α • d)) t ≤ α ^ 2 * (M * ‖d‖ ^ 2) := by
  have hz := mapsTo_unitInterval_add_smul x d α hseg ht
  have hprofile : ContDiffAt ℝ 2 (profile f x (α • d)) t :=
    (hC2.contDiffAt (hD.mem_nhds hz)).comp t (contDiff_add_smul x d α).contDiffAt
  have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc_zero_one
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs hprofile ht,
    iteratedDerivWithin_two_scaledProfile f x d α t hD hseg hC2 ht]
  exact mul_le_mul_of_nonneg_left
    (by rw [real_inner_comm]; exact
      ((fderiv ℝ (∇ f) _).inner_apply_bounds_of_norm_le M (hbound _ hz) d).2)
    (sq_nonneg α)

private lemma profile_le_quadratic_of_hessian_bound
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α M : ℝ)
    (hD : IsOpen D) (hseg : segment ℝ x (x + α • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) (hbound : ∀ z ∈ D, ‖fderiv ℝ (∇ f) z‖ ≤ M) :
    profile f x d α ≤ f x + α * inner ℝ (∇ f x) d + (M / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  let φ := profile f x (α • d)
  obtain ⟨ξ, hξ, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := φ) (x := 1) (x₀ := 0) (n := 1) zero_ne_one
    (contDiffOn_scaledProfile f x d α hseg hC2)
  have hcurvature := iteratedDeriv_two_scaledProfile_le f x d α M hD hseg hC2 hbound
    (Set.uIoo_subset_uIcc_self hξ)
  rw [taylorWithinEval_succ, taylor_within_zero_eval] at hTaylor
  change φ 1 - (φ 0 + _ • iteratedDerivWithin 1 (profile f x (α • d))
    (Set.uIcc (0 : ℝ) 1) 0) = _ at hTaylor
  rw [iteratedDerivWithin_one_scaledProfile_zero f x d α hD hseg hC2] at hTaylor
  simp only [sub_zero, one_pow, smul_eq_mul, φ, profile_zero, profile_smul_direction_one] at hTaylor
  linarith

/-- An exact line search along a descent direction achieves a decrease of at least the
squared gradient norm times the squared cosine of the search angle, divided by `2 * M`,
when the Hessian operator norm is bounded by `M` on an open neighborhood of the step segment. -/
theorem decrease_ge_cos_sq_of_isExact
    {D : Set Point} (f : Point → ℝ) (xk dk : Point) (αk M : ℝ)
    (hM : 0 < M)
    (h_descent : IsDescentDirectionAt f xk dk)
    (h_exactLineSearch : IsExactLineSearchStepOnNonnegativeRay f xk dk αk)
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + αk • dk) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (h_hessianBound : ∀ z ∈ D, ‖fderiv ℝ (∇ f) z‖ ≤ M) :
    f xk - f (xk + αk • dk) ≥
      (1 / (2 * M)) * ‖∇ f xk‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle dk (-(∇ f xk)))) ^ (2 : ℕ) := by
  have hαk := step_pos_of_descent f xk dk αk h_descent h_exactLineSearch
  have hnorm : 0 < ‖dk‖ := norm_pos_iff.mpr h_descent.direction_ne
  let slope := inner ℝ (∇ f xk) dk
  let curvature := M * ‖dk‖ ^ 2
  have hcurvature : 0 < curvature := mul_pos hM (sq_pos_of_pos hnorm)
  let ψ := profile f xk (αk • dk)
  have hψC2 : ContDiffOn ℝ 2 ψ (Set.Icc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using contDiffOn_scaledProfile f xk dk αk h_segment hC2
  have hψ0 : deriv ψ 0 = αk * slope := by
    simpa [ψ, slope, inner_smul_right] using
      deriv_lineSearchObjective_apply f xk (αk • dk) 0
        (by simpa only [zero_smul, add_zero] using h_descent.differentiableAt)
  have hstep_mem := h_segment (right_mem_segment ℝ xk (xk + αk • dk))
  have hψ1diff : DifferentiableAt ℝ ψ 1 := by
    change DifferentiableAt ℝ (f ∘ fun t : ℝ ↦ xk + t • (αk • dk)) 1
    apply DifferentiableAt.comp
    · exact (hC2.contDiffAt (hD.mem_nhds (by simpa only [one_smul] using hstep_mem))).differentiableAt
        (by norm_num)
    · exact (AffineMap.hasDerivAt_add_smul xk dk αk 1).differentiableAt
  have hψ1 : deriv ψ 1 = 0 := by
    have hmin : IsMinOn ψ (Set.Ici 0) 1 := by
      intro t ht
      simpa only [ψ, Set.mem_setOf_eq, profile_smul_direction_one, profile_apply, smul_smul, one_mul] using
        h_exactLineSearch.optimal (mul_nonneg (Set.mem_Ici.mp ht) hαk.le)
    exact (hmin.isLocalMin (Ici_mem_nhds zero_lt_one)).deriv_eq_zero
  have hslope : slope < 0 := h_descent.inner_gradient_neg
  have hψ0diff : DifferentiableAt ℝ ψ 0 :=
    differentiableAt_of_deriv_ne_zero (by rw [hψ0]; exact mul_ne_zero hαk.ne' hslope.ne)
  have htrial := hψC2.deriv_sub_le_mul_sub_of_iteratedDeriv_two_le (M := αk ^ 2 * curvature)
    zero_lt_one hψ0diff hψ1diff fun t ht ↦
      iteratedDeriv_two_scaledProfile_le f xk dk αk M hD h_segment hC2 h_hessianBound
        (Set.mem_uIcc_of_le ht.1.le ht.2.le)
  rw [hψ1, hψ0, zero_sub, sub_zero, mul_one, ← mul_neg, pow_two, mul_assoc] at htrial
  let αbar := -slope / curvature
  have hαbar_nonneg : 0 ≤ αbar := div_nonneg (neg_nonneg.mpr hslope.le) hcurvature.le
  have hαbar_le : αbar ≤ αk := (div_le_iff₀ hcurvature).2
    (le_of_mul_le_mul_left htrial hαk)
  have hseg := (segment_subset_of_step_le xk dk hαk hαbar_nonneg hαbar_le).trans h_segment
  have hmodel := profile_le_quadratic_of_hessian_bound f xk dk αbar M hD hseg hC2 h_hessianBound
  have hcompare := h_exactLineSearch.optimal hαbar_nonneg
  simp only [profile_apply] at hcompare
  rw [profile_apply] at hmodel
  have heval : -(αbar * slope) - (M / 2) * αbar ^ 2 * ‖dk‖ ^ 2 =
      (1 / (2 * M)) * ((-slope / ‖dk‖) ^ 2) := by
    dsimp [αbar, curvature]
    field_simp [hM.ne', hnorm.ne']
    ring
  have hdecrease : f xk - f (xk + αk • dk) ≥ -(αbar * slope) -
      (M / 2) * αbar ^ 2 * ‖dk‖ ^ 2 := by
    change f (xk + αbar • dk) ≤ f xk + αbar * slope +
      (M / 2) * αbar ^ 2 * ‖dk‖ ^ 2 at hmodel
    linarith
  rw [heval, show slope = inner ℝ (∇ f xk) dk from rfl,
    sq_gradient_inner_div_norm_eq_norm_sq_mul_cos_sq, ← mul_assoc] at hdecrease
  exact hdecrease

/-- On a step segment contained in the ball where the objective is `C²` and its Hessian
quadratic form is bounded above by `M * ‖y‖²`, every shorter nonnegative trial step
satisfies the quadratic upper model with coefficient `M / 2`. -/
theorem profile_le_quadratic_on_Icc
    (f : Point → ℝ) (xStar : Point) (ε M : ℝ)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (h_hessianUpper : ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
      inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ))
    {xk dk : Point} {αk a : ℝ}
    (hαk : 0 < αk)
    (ha : a ∈ Set.Icc (0 : ℝ) αk)
    (h_segment : segment ℝ xk (xk + αk • dk) ⊆ Metric.ball xStar ε) :
    profile f xk dk a ≤
      profile f xk dk 0 + a * inner ℝ (∇ f xk) dk +
        (M / 2) * a ^ (2 : ℕ) * ‖dk‖ ^ (2 : ℕ) := by
  have hseg := (segment_subset_of_step_le xk dk hαk ha.1 ha.2).trans h_segment
  let φ := profile f xk (a • dk)
  obtain ⟨ξ, hξ, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := φ) (x := 1) (x₀ := 0) (n := 1) zero_ne_one
    (contDiffOn_scaledProfile f xk dk a hseg hC2)
  have hξu := Set.uIoo_subset_uIcc_self hξ
  have hz := AffineMap.mapsTo_unitInterval_add_smul xk dk a hseg hξu
  have hφξ : ContDiffAt ℝ 2 (profile f xk (a • dk)) ξ :=
    (hC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).comp ξ
      (AffineMap.contDiff_add_smul xk dk a).contDiffAt
  have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
    simpa only [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc_zero_one
  have hsecond : iteratedDeriv 2 φ ξ ≤ a ^ 2 * (M * ‖dk‖ ^ 2) := by
    change iteratedDeriv 2 (profile f xk (a • dk)) ξ ≤ _
    rw [← iteratedDerivWithin_eq_iteratedDeriv hs hφξ hξu,
      iteratedDerivWithin_two_scaledProfile f xk dk a ξ Metric.isOpen_ball hseg hC2 hξu]
    exact mul_le_mul_of_nonneg_left (h_hessianUpper hz dk) (sq_nonneg a)
  rw [taylorWithinEval_succ, taylor_within_zero_eval] at hTaylor
  change φ 1 - (φ 0 + _ • iteratedDerivWithin 1 (profile f xk (a • dk))
    (Set.uIcc (0 : ℝ) 1) 0) = _ at hTaylor
  rw [iteratedDerivWithin_one_scaledProfile_zero f xk dk a Metric.isOpen_ball hseg hC2] at hTaylor
  simp only [sub_zero, one_pow, smul_eq_mul, φ, profile_zero, profile_smul_direction_one] at hTaylor
  rw [profile_zero]
  linarith

/-- Two consecutive iterates in the local Hessian-bounded ball satisfy a decrease
estimate for exact line search. Given a positive Hessian lower bound and angle margin
`μ` at nonstationary iterates, the decrease is at least `(sin μ)² / (2 * M)` times
the squared gradient norm, where `M` is the Hessian quadratic-form upper bound. -/
theorem decrease_ge_sin_sq_of_exact
    (f : Point → ℝ) (x d : ℕ → Point) (α : ℕ → ℝ) (xStar : Point) (ε m M μ : ℝ)
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (_h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ))
    {k : ℕ}
    (hxk : x k ∈ Metric.ball xStar ε)
    (hxk1 : x (k + 1) ∈ Metric.ball xStar ε) :
    ((Real.sin μ) ^ (2 : ℕ) / (2 * M)) * ‖∇ f (x k)‖ ^ (2 : ℕ) ≤
      f (x k) - f (x (k + 1)) := by
  by_cases hgrad : ∇ f (x k) = 0
  · have hopt := (h_exactLineSearch k).optimal (show (0 : ℝ) ≤ 0 from le_rfl)
    have hstep : f (x (k + 1)) ≤ f (x k) := by
      simpa only [h_update k, profile_apply, zero_smul, add_zero] using hopt
    simpa [hgrad] using sub_nonneg.mpr hstep
  · have hdesc := h_descent k hgrad
    have hdpos : 0 < ‖d k‖ ^ (2 : ℕ) := pow_pos (norm_pos_iff.mpr hdesc.direction_ne) 2
    have hm_le_M : m ≤ M := by
      have hcompare := (h_hessianLower hxk (d k)).trans (h_hessianUpper hxk (d k))
      exact le_of_mul_le_mul_right (by simpa only [mul_comm] using hcompare) hdpos
    have hMpos := hm.trans_le hm_le_M
    have hsegment : segment ℝ (x k) (x k + α k • d k) ⊆ Metric.ball xStar ε := by
      simpa only [← h_update k] using (convex_ball xStar ε).segment_subset hxk hxk1
    have hnorm : ∀ z ∈ Metric.ball xStar ε, ‖fderiv ℝ (∇ f) z‖ ≤ M := by
      intro z hz
      let H := fderiv ℝ (∇ f) z
      have hsymm : H.IsSymmetric := by
        simpa only [H, hessian_def] using (hessian_isSelfAdjoint
          (hC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz))).isSymmetric
      change ‖H‖ ≤ M
      rw [H.norm_eq_iSup_rayleighQuotient hsymm]
      refine ciSup_le fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv, ContinuousLinearMap.rayleighQuotient, hMpos.le]
      · have hsq : 0 < ‖v‖ ^ (2 : ℕ) := pow_pos (norm_pos_iff.mpr hv) 2
        have hnonneg : 0 ≤ inner ℝ v (H v) :=
          (mul_nonneg hm.le hsq.le).trans (h_hessianLower hz v)
        have hrayleigh : H.rayleighQuotient v = inner ℝ v (H v) / ‖v‖ ^ (2 : ℕ) := by
          simp only [ContinuousLinearMap.rayleighQuotient,
            ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm]
        rw [hrayleigh, abs_of_nonneg (div_nonneg hnonneg hsq.le)]
        exact (div_le_iff₀ hsq).2 (h_hessianUpper hz v)
    have hdrop := decrease_ge_cos_sq_of_isExact f (x k) (d k) (α k) M hMpos hdesc
      (h_exactLineSearch k) Metric.isOpen_ball hsegment hC2 hnorm
    have hsin : 0 < Real.sin μ :=
      sin_pos_of_angle_le_pi_div_two_sub (d k) (-(∇ f (x k))) hμ (h_angle k hgrad)
    have hcos : Real.sin μ ≤ Real.cos (InnerProductGeometry.angle (d k) (-(∇ f (x k)))) := by
      simpa only [Real.cos_pi_div_two_sub] using
        Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
          (by linarith [Real.pi_pos]) (h_angle k hgrad)
    have hsq := pow_le_pow_left₀ hsin.le hcos 2
    have hscaled := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ (1 / (2 * M)) * ‖∇ f (x k)‖ ^ (2 : ℕ) by positivity)
    rw [← h_update k] at hdrop
    simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using
      hscaled.trans hdrop

end LineSearch
