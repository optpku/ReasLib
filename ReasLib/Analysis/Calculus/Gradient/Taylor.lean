/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.Asymptotics.Defs
import ReasLib.Analysis.Calculus.FDeriv.Taylor
import ReasLib.Analysis.Calculus.FDeriv.Second
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Second-order Taylor expansions on Hilbert spaces

The Taylor formula for a real-valued function uses the gradient for the
linear term and half the Hessian quadratic form for the second-order term,
with a remainder that is little-o of the squared displacement.
`HasSecondOrderExpansionAt` also packages expansions with prescribed
coefficients. Its linear coefficient gives the gradient, its quadratic
coefficient can be replaced by its self-adjoint part, and restriction to a
line gives a scalar expansion. A continuous gradient near the base point
with a Fréchet derivative there supplies such an expansion.
-/

open Asymptotics
open scoped Topology

/-- A real-valued function on a real Hilbert space that has a Fréchet derivative near `f`
and whose derivative map is differentiable at `f` admits a second-order Taylor expansion.
The linear and quadratic terms are given by the gradient and Hessian at `f`, and the
remainder is little-o of the squared norm of the increment at zero. -/
public theorem secondOrderTaylorFormulaAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H)
    (hJ₁ : ∀ᶠ y in 𝓝 f, HasFDerivAt J (fderiv ℝ J y) y)
    (hJ₂ : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) f) f) :
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h := by
  let r : H → ℝ := fun h ↦
    J (f + h) - J f - fderiv ℝ J f h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ J) f h h
  refine ⟨r, hJ₂.second_order_taylor_isLittleO hJ₁, ?_⟩
  intro h
  rw [inner_gradient_left, hessian_inner]
  dsimp [r]
  ring

/-- A real-valued function J that is C² at f admits a second-order Taylor expansion at f
with linear term given by the gradient and quadratic term given by half the Hessian
quadratic form. A single remainder is little-o of the squared increment norm at zero
and gives the expansion at every increment. -/
public theorem secondOrderTaylorFormulaAt_of_contDiffAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H)
    (hJ : ContDiffAt ℝ 2 J f) :
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h := by
  obtain ⟨hJ₁, hJ₂⟩ := hJ.hasSecondFDerivData
  exact secondOrderTaylorFormulaAt J f hJ₁ hJ₂

open scoped Gradient InnerProductSpace Interval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real-valued function has a second-order expansion at `x` with linear coefficient `g`
and quadratic operator `H` if its affine and quadratic model leaves a remainder that
is little-o of the squared increment norm at zero. -/
@[expose] public def HasSecondOrderExpansionAt
    (f : E → ℝ) (g : E) (H : E →L[ℝ] E) (x : E) : Prop :=
  (fun h ↦ f (x + h) - (f x + ⟪g, h⟫_ℝ + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ)) =o[𝓝 (0 : E)]
    fun h ↦ ‖h‖ ^ (2 : ℕ)

namespace HasSecondOrderExpansionAt

variable {f : E → ℝ} {x g : E} {H : E →L[ℝ] E}

variable [CompleteSpace E] in
/-- The total gradient of a scalar function viewed as a vector field. -/
private abbrev total_gradient_field (f : E → ℝ) : E → E :=
  fun y ↦ ∇ f y

variable [CompleteSpace E] in
/-- Continuity on a ball transfers to the same gradient written as a vector field. -/
private lemma total_gradient_field_continuousOn
    {r : ℝ}
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r)) :
    ContinuousOn (total_gradient_field f) (Metric.ball x r) :=
  hcont_nhds

variable [CompleteSpace E] in
/-- A Fréchet derivative of the gradient is also a derivative of its total vector field. -/
private lemma total_gradient_field_hasFDerivAt
    (hgrad : HasFDerivAt (∇ f) H x) :
    HasFDerivAt (total_gradient_field f) H x :=
  hgrad

variable [CompleteSpace E] in
/-- The quadratic form of a continuous linear operator equals that of its adjoint average. -/
private lemma quadratic_form_adjointAverage_eq
    (h : E) :
    ⟪((1 / 2 : ℝ) • (H + H.adjoint)) h, h⟫_ℝ = ⟪H h, h⟫_ℝ := by
  have hadj : ⟪H.adjoint h, h⟫_ℝ = ⟪H h, h⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  calc
    ⟪((1 / 2 : ℝ) • (H + H.adjoint)) h, h⟫_ℝ
        = (1 / 2 : ℝ) * ⟪(H + H.adjoint) h, h⟫_ℝ := by
          rw [smul_apply, real_inner_smul_left]
    _ = (1 / 2 : ℝ) * (⟪H h, h⟫_ℝ + ⟪H.adjoint h, h⟫_ℝ) := by
          simp [inner_add_left]
    _ = (1 / 2 : ℝ) * (⟪H h, h⟫_ℝ + ⟪H h, h⟫_ℝ) := by
          rw [hadj]
    _ = ⟪H h, h⟫_ℝ := by
          ring

/-- The quadratic model term is bounded by a constant times the squared increment norm. -/
private lemma quadraticTermQuadraticBound :
    (fun h : E ↦ (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ) =O[𝓝 (0 : E)]
      fun h ↦ ‖h‖ ^ (2 : ℕ) := by
  refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖H‖) ?_
  refine Filter.Eventually.of_forall fun h ↦ ?_
  calc
    ‖(1 / 2 : ℝ) * ⟪H h, h⟫_ℝ‖ = (1 / 2 : ℝ) * ‖⟪H h, h⟫_ℝ‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / 2 : ℝ) * (‖H h‖ * ‖h‖) := by
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) (H h) h) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖H‖ * ‖h‖ * ‖h‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (H.le_opNorm h) (norm_nonneg h)) (by positivity)
    _ = ((1 / 2 : ℝ) * ‖H‖) * (‖h‖ ^ (2 : ℕ)) := by
      ring
    _ = ((1 / 2 : ℝ) * ‖H‖) * ‖‖h‖ ^ (2 : ℕ)‖ := by
      have hpow : 0 ≤ ‖h‖ ^ (2 : ℕ) := by
        positivity
      rw [Real.norm_of_nonneg hpow]

/-- The quadratic model term is little-o of the increment at zero. -/
private lemma quadraticTermSublinear :
    (fun h : E ↦ (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ) =o[𝓝 (0 : E)]
      fun h ↦ h := by
  exact (quadraticTermQuadraticBound (H := H)).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (E' := E) (n := 2) (by norm_num))

variable [CompleteSpace E] in
/-- The linear coefficient of a second-order expansion is a gradient at the basepoint. -/
public theorem hasGradientAt
    (hExp : HasSecondOrderExpansionAt f g H x) :
    HasGradientAt f g x := by
  have hMain :
      (fun h : E ↦
        f (x + h) - (f x + ⟪g, h⟫_ℝ + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ)) =o[
          𝓝 (0 : E)] fun h ↦ h :=
    Asymptotics.IsLittleO.trans hExp
      (Asymptotics.isLittleO_norm_pow_id (E' := E) (n := 2) (by norm_num))
  have hSum := hMain.add (quadraticTermSublinear (H := H))
  exact
    (hasGradientAt_iff_isLittleO_nhds_zero
      (𝕜 := ℝ) (F := E) (f := f) (f' := g) (x := x)).2 <|
      by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hSum

variable [CompleteSpace E] in
/-- The Fréchet derivative of the gradient gives a little-o remainder in increment coordinates. -/
private lemma gradientDerivativeRemainderAtZero
    (hg : HasGradientAt f g x)
    (hgrad : HasFDerivAt (∇ f) H x) :
    (fun k : E ↦ ∇ f (x + k) - g - H k) =o[𝓝 (0 : E)]
      fun k : E ↦ k := by
  have hgrad_field :
      HasFDerivAt (total_gradient_field f) H x :=
    HasSecondOrderExpansionAt.total_gradient_field_hasFDerivAt
      (f := f) (x := x) (H := H) hgrad
  have hsmall :
      (fun k : E ↦ total_gradient_field f (x + k) - g - H k) =o[
        𝓝 (0 : E)] fun k : E ↦ k := by
    simpa [hg.gradient, total_gradient_field, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      using
        (hasFDerivAt_iff_isLittleO_nhds_zero
          (f := total_gradient_field f) (f' := H) (x := x)).mp hgrad_field
  simpa [total_gradient_field] using hsmall

/-- A segment starting at the center of a ball and ending in the ball lies inside the ball. -/
private lemma segment_point_mem_ball
    {r : ℝ} (hr : 0 < r) {h : E} (hh : ‖h‖ < r) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • h ∈ Metric.ball x r := by
  have hnorm_le : ‖t • h‖ ≤ ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg h, ht.1, ht.2]
  have hnorm : ‖t • h‖ < r := lt_of_le_of_lt hnorm_le hh
  have _ : 0 < r := hr
  simpa [Metric.mem_ball, dist_eq_norm] using hnorm

variable [CompleteSpace E] in
/-- The derivative of the corrected remainder along a short segment is the inner product of
the gradient linearization error with the segment direction. -/
private lemma segment_quadratic_remainder_hasDerivAt
    {r : ℝ} (hr : 0 < r)
    (hgrad_nhds : ∀ y ∈ Metric.ball x r, HasGradientAt f (∇ f y) y)
    {h : E} (hh : ‖h‖ < r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun u : ℝ ↦
        f (x + u • h) - f x - u * ⟪g, h⟫_ℝ -
          (1 / 2 : ℝ) * u ^ (2 : ℕ) * ⟪H h, h⟫_ℝ)
      ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ t := by
  have hy : HasGradientAt f (∇ f (x + t • h)) (x + t • h) :=
    hgrad_nhds (x + t • h) (segment_point_mem_ball (x := x) hr hh ht)
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • h) h t := by
    simpa [one_smul] using (((hasDerivAt_id t).smul_const h).const_add x)
  have hseg :
      HasDerivAt (fun u : ℝ ↦ f (x + u • h)) ((fderiv ℝ f (x + t • h)) h) t := by
    have hf : HasFDerivAt f (fderiv ℝ f (x + t • h)) (x + t • h) :=
      hy.hasFDerivAt.differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt t hline
  have hlin : HasDerivAt (fun u : ℝ ↦ u * ⟪g, h⟫_ℝ) ⟪g, h⟫_ℝ t := by
    simpa [one_mul] using (hasDerivAt_id t).mul_const ⟪g, h⟫_ℝ
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ (2 : ℕ)) (2 * t) t := by
    have hp := (hasDerivAt_id t).fun_pow 2
    norm_num [id] at hp
    exact hp
  have hquad :
      HasDerivAt
        (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (2 : ℕ) * ⟪H h, h⟫_ℝ)
        (t * ⟪H h, h⟫_ℝ) t := by
    have hconst :
        HasDerivAt
          (fun u : ℝ ↦ ((1 / 2 : ℝ) * ⟪H h, h⟫_ℝ) * (u ^ (2 : ℕ)))
          (((1 / 2 : ℝ) * ⟪H h, h⟫_ℝ) * (2 * t)) t :=
    HasDerivAt.const_mul ((1 / 2 : ℝ) * ⟪H h, h⟫_ℝ) hsq
    convert hconst using 1
    · funext u
      ring
    · ring
  have hmain :
      HasDerivAt
        (fun u : ℝ ↦
          f (x + u • h) - f x - u * ⟪g, h⟫_ℝ -
            (1 / 2 : ℝ) * u ^ (2 : ℕ) * ⟪H h, h⟫_ℝ)
        (((fderiv ℝ f (x + t • h)) h) - ⟪g, h⟫_ℝ - t * ⟪H h, h⟫_ℝ) t := by
    simpa only [sub_zero] using
      ((hseg.fun_sub (hasDerivAt_const t (f x))).fun_sub hlin).fun_sub hquad
  simpa only [hy.fderiv_apply, inner_sub_left, real_inner_smul_left] using hmain

/-- Pairing a continuous vector field with a fixed direction preserves continuity on the same set. -/
private lemma segment_pair_continuousOn
    {s : Set ℝ} {v : ℝ → E} (hv : ContinuousOn v s) (h : E) :
    ContinuousOn (fun t : ℝ ↦ ⟪v t, h⟫_ℝ) s := by
  exact hv.inner continuousOn_const

/-- The affine segment map `t ↦ x + t • h` is continuous on `[0,1]`. -/
private lemma segment_affine_map_continuousOn
    (h : E) :
    ContinuousOn (fun t : ℝ ↦ x + t • h) (Set.Icc (0 : ℝ) 1) := by
  have hseg : Continuous (fun t : ℝ ↦ x + t • h) := by
    exact
      continuous_const.add
        (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ h))
  exact hseg.continuousOn

/-- The affine gradient model `t ↦ g + t • H h` is continuous on `[0,1]`. -/
private lemma segment_affine_model_continuousOn
    (h : E) :
    ContinuousOn (fun t : ℝ ↦ g + t • H h) (Set.Icc (0 : ℝ) 1) := by
  have hmodel : Continuous (fun t : ℝ ↦ g + t • H h) := by
    exact
      continuous_const.add
        (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ H h))
  exact hmodel.continuousOn

/-- A vector field continuous on a ball remains continuous after restriction to a short segment
and subtraction of an affine model. -/
private lemma segment_model_continuousOn_of_vector_field
    {G : E → E}
    {r : ℝ} (hr : 0 < r)
    (hcont_nhds : ContinuousOn G (Metric.ball x r))
    {h : E} (hh : ‖h‖ < r) :
    ContinuousOn (fun t : ℝ ↦ G (x + t • h) - g - t • H h) (Set.Icc (0 : ℝ) 1) := by
  have hmaps :
      Set.MapsTo (fun t : ℝ ↦ x + t • h) (Set.Icc (0 : ℝ) 1) (Metric.ball x r) := by
    intro t ht
    exact segment_point_mem_ball (x := x) hr hh ht
  have hpull :
      ContinuousOn (fun t : ℝ ↦ G (x + t • h)) (Set.Icc (0 : ℝ) 1) := by
    exact hcont_nhds.comp' (segment_affine_map_continuousOn (x := x) h) hmaps
  simp only [sub_sub]
  exact hpull.sub (segment_affine_model_continuousOn (g := g) (H := H) h)

/-- A vector field continuous on a ball pulls back along a short segment to a function
continuous at each parameter in `[0,1]`. -/
private lemma segment_vector_field_continuousAt
    {G : E → E}
    {r : ℝ} (hr : 0 < r)
    (hcont_nhds : ContinuousOn G (Metric.ball x r))
    {h : E} (hh : ‖h‖ < r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun s : ℝ ↦ G (x + s • h)) t := by
  have hy : x + t • h ∈ Metric.ball x r :=
    segment_point_mem_ball (x := x) hr hh ht
  have hG_at : ContinuousAt G (x + t • h) := by
    exact (hcont_nhds (x + t • h) hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)
  have hseg : ContinuousAt (fun s : ℝ ↦ x + s • h) t := by
    exact
      (continuous_const.add
        (continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ h))).continuousAt
  exact ContinuousAt.comp' (f := fun s : ℝ ↦ x + s • h) hG_at hseg

variable [CompleteSpace E] in
/-- A gradient continuous on a ball pulls back along a short segment to a function continuous
at each parameter in `[0,1]`. -/
private lemma segment_raw_gradient_continuousAt
    {r : ℝ} (hr : 0 < r)
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r))
    {h : E} (hh : ‖h‖ < r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun s : ℝ ↦ ∇ f (x + s • h)) t := by
  simpa [total_gradient_field] using
    segment_vector_field_continuousAt
      (x := x) (G := total_gradient_field f) hr
      (HasSecondOrderExpansionAt.total_gradient_field_continuousOn
        (f := f) (x := x) hcont_nhds)
      hh ht

variable [CompleteSpace E] in
/-- The gradient linearization error is continuous along a short segment when the gradient
is continuous on the enclosing ball. -/
private lemma segment_gradient_model_continuousOn
    {r : ℝ} (hr : 0 < r)
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r))
    {h : E} (hh : ‖h‖ < r) :
    ContinuousOn (fun t : ℝ ↦ ∇ f (x + t • h) - g - t • H h) (Set.Icc (0 : ℝ) 1) := by
  simpa [total_gradient_field] using
    segment_model_continuousOn_of_vector_field
      (x := x) (g := g) (H := H) (G := total_gradient_field f) hr
      (HasSecondOrderExpansionAt.total_gradient_field_continuousOn
        (f := f) (x := x) hcont_nhds)
      hh

variable [CompleteSpace E] in
/-- Pairing the continuous gradient linearization error with the segment direction gives
a continuous scalar integrand on `[0,1]`. -/
private lemma segment_quadratic_integrand_continuous
    {r : ℝ} (hr : 0 < r)
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r))
    {h : E} (hh : ‖h‖ < r) :
    ContinuousOn
      (fun t : ℝ ↦ ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ)
      (Set.Icc (0 : ℝ) 1) := by
  exact
    segment_pair_continuousOn
      (segment_gradient_model_continuousOn
        (f := f) (x := x) (g := g) (H := H) hr hcont_nhds hh) h

variable [CompleteSpace E] in
/-- The corrected quadratic remainder is the integral of the gradient linearization error
paired with the segment direction. -/
private lemma segment_quadratic_remainder_eq_integral
    {r : ℝ} (hr : 0 < r)
    (hgrad_nhds : ∀ y ∈ Metric.ball x r, HasGradientAt f (∇ f y) y)
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r))
    {h : E} (hh : ‖h‖ < r) :
    f (x + h) - (f x + ⟪g, h⟫_ℝ + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ) =
      ∫ t in 0..1, ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ := by
  let F : ℝ → ℝ := fun u ↦
    f (x + u • h) - f x - u * ⟪g, h⟫_ℝ -
      (1 / 2 : ℝ) * u ^ (2 : ℕ) * ⟪H h, h⟫_ℝ
  have hFTC :
      ∫ t in 0..1, ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ = F 1 - F 0 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F)
      (f' := fun t : ℝ ↦ ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ)
      (by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le zero_le_one] using ht
        simpa [F] using
          segment_quadratic_remainder_hasDerivAt
            (f := f) (x := x) (g := g) (H := H) hr hgrad_nhds hh ht')
      ((segment_quadratic_integrand_continuous
        (f := f) (x := x) (g := g) (H := H) hr hcont_nhds hh).intervalIntegrable_of_Icc
        zero_le_one)
  have hF0 : F 0 = 0 := by
    simp [F]
  calc
    f (x + h) - (f x + ⟪g, h⟫_ℝ + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ)
        = F 1 := by
          simp [F]
          ring
    _ = F 1 - F 0 := by rw [hF0, sub_zero]
    _ = ∫ t in 0..1, ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ := by
          symm
          exact hFTC

/-- Scaling by a real parameter in `[0,1]` does not increase the norm. -/
private lemma norm_smul_le_of_mem_Icc
    {h : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖t • h‖ ≤ ‖h‖ := by
  calc
    ‖t • h‖ = t * ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
    _ = ‖h‖ := by
      ring

/-- Scaling a displacement by a real parameter in `[0,1]` preserves membership in a ball centered at zero. -/
private lemma smul_mem_ball_zero_of_mem_Icc
    {δ : ℝ} {h : E} (hh : h ∈ Metric.ball (0 : E) δ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • h ∈ Metric.ball (0 : E) δ := by
  rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hh
  rw [Metric.mem_ball, dist_eq_norm, sub_zero]
  calc
    ‖t • h‖ = t * ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
    _ ≤ ‖h‖ := by
      nlinarith [norm_nonneg h, ht.1, ht.2]
    _ < δ := hh

variable [CompleteSpace E] in
/-- For sufficiently small increments, the gradient linearization error is uniformly bounded
along the segment by any positive multiple of the scaled increment norm. -/
private lemma scaledSegmentDerivativeRemainderBound
    (hg : HasGradientAt f g x)
    (hgrad : HasFDerivAt (∇ f) H x) :
    ∀ ε > 0,
      ∀ᶠ h : E in 𝓝 (0 : E),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖∇ f (x + t • h) - g - H (t • h)‖ ≤ ε * ‖t • h‖ := by
  intro ε hε
  have hderiv :=
    HasSecondOrderExpansionAt.gradientDerivativeRemainderAtZero
      (f := f) (x := x) (g := g) (H := H) hg hgrad
  have hsmall :
      ∀ᶠ k : E in 𝓝 (0 : E),
        ‖∇ f (x + k) - g - H k‖ ≤ ε * ‖k‖ :=
    hderiv.bound hε
  rcases Metric.eventually_nhds_iff_ball.mp hsmall with ⟨δ, hδ, hδbound⟩
  refine (Metric.eventually_nhds_iff_ball (x := (0 : E))).2 ?_
  refine ⟨δ, hδ, ?_⟩
  intro h hh t ht
  have hth : t • h ∈ Metric.ball (0 : E) δ :=
    smul_mem_ball_zero_of_mem_Icc hh ht
  exact hδbound (t • h) hth

variable [CompleteSpace E] in
/-- The Fréchet derivative of the gradient bounds the scalar segment integrand by
`ε * t * ‖h‖²` uniformly in `t ∈ [0,1]` for sufficiently small `h`. -/
private lemma gradient_linearization_on_segment_abs_le
    (hg : HasGradientAt f g x)
    (hgrad : HasFDerivAt (∇ f) H x) :
    ∀ ε > 0,
      ∀ᶠ h : E in 𝓝 (0 : E),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ| ≤ ε * t * ‖h‖ ^ (2 : ℕ) := by
  intro ε hε
  have hvectorBound :=
    scaledSegmentDerivativeRemainderBound
      (f := f) (x := x) (g := g) (H := H) hg hgrad ε hε
  rcases Metric.eventually_nhds_iff_ball.mp hvectorBound with ⟨δ, hδ, hδbound⟩
  refine (Metric.eventually_nhds_iff_ball (x := (0 : E))).2 ?_
  refine ⟨δ, hδ, ?_⟩
  intro h hh t ht
  have hbound : ‖∇ f (x + t • h) - g - t • H h‖ ≤ ε * ‖t • h‖ := by
    simpa [ContinuousLinearMap.map_smul] using hδbound h hh t ht
  have hinner :
      |⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ| ≤
        ‖∇ f (x + t • h) - g - t • H h‖ * ‖h‖ := by
    simpa [Real.norm_eq_abs] using
      (norm_inner_le_norm (𝕜 := ℝ) (∇ f (x + t • h) - g - t • H h) h)
  calc
    |⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ| ≤
        ‖∇ f (x + t • h) - g - t • H h‖ * ‖h‖ := hinner
    _ ≤ (ε * ‖t • h‖) * ‖h‖ := by
      gcongr
    _ = ε * t * ‖h‖ ^ (2 : ℕ) := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      ring

variable [CompleteSpace E] in
/-- A genuine continuous gradient on a ball and its Fréchet derivative at the center
give a second-order expansion there. -/
private lemma of_local_gradient_aux
    {r : ℝ} (hr : 0 < r)
    (hgrad_nhds : ∀ y ∈ Metric.ball x r, HasGradientAt f (∇ f y) y)
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r))
    (hg : HasGradientAt f g x)
    (hgrad : HasFDerivAt (∇ f) H x) :
    HasSecondOrderExpansionAt f g H x := by
  rw [HasSecondOrderExpansionAt, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsegmentBound :=
    gradient_linearization_on_segment_abs_le
      (f := f) (x := x) (g := g) (H := H) hg hgrad (2 * ε) (by positivity)
  rcases Metric.eventually_nhds_iff_ball.mp hsegmentBound with ⟨δ, hδ, hδbound⟩
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro h hh
  rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hh
  have hhδ : h ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact lt_of_lt_of_le hh (min_le_left _ _)
  have hhr : ‖h‖ < r := by
    exact lt_of_lt_of_le hh (min_le_right _ _)
  have hEq := segment_quadratic_remainder_eq_integral
    (g := g) (H := H) hr hgrad_nhds hcont_nhds hhr
  have hmajorant_integrable :
      IntervalIntegrable (fun t : ℝ ↦ (2 * ε) * t * ‖h‖ ^ (2 : ℕ)) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hnorm_integral :
      ‖(∫ t in 0..1, ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ)‖ ≤
        (∫ t in 0..1, (2 * ε) * t * ‖h‖ ^ (2 : ℕ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hmajorant_integrable
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
    simpa [Real.norm_eq_abs] using hδbound h hhδ t ht'
  have hmajorant_eval :
      (∫ t in 0..1, (2 * ε) * t * ‖h‖ ^ (2 : ℕ)) = ε * ‖h‖ ^ (2 : ℕ) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  have hbound :
      ‖f (x + h) - (f x + ⟪g, h⟫_ℝ + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ)‖ ≤
        ε * ‖h‖ ^ (2 : ℕ) := by
    rw [hEq]
    calc
      ‖(∫ t in 0..1, ⟪∇ f (x + t • h) - g - t • H h, h⟫_ℝ)‖ ≤
          (∫ t in 0..1, (2 * ε) * t * ‖h‖ ^ (2 : ℕ)) := hnorm_integral
      _ = ε * ‖h‖ ^ (2 : ℕ) := hmajorant_eval
  simpa [Real.norm_of_nonneg (by positivity)] using hbound

variable [CompleteSpace E] in
/-- Replacing the quadratic coefficient by its adjoint average preserves the second-order expansion. -/
public theorem iff_adjointAverage :
    HasSecondOrderExpansionAt f g H x ↔
      HasSecondOrderExpansionAt f g ((1 / 2 : ℝ) • (H + H.adjoint)) x := by
  simp only [HasSecondOrderExpansionAt, quadratic_form_adjointAverage_eq]

/-- The squared norm of a line increment `t • d` is bounded by a constant times `t²`. -/
private lemma lineNormSquareQuadraticBound
    (d : E) :
    (fun t : ℝ ↦ ‖t • d‖ ^ (2 : ℕ)) =O[𝓝 (0 : ℝ)] fun t ↦ t ^ (2 : ℕ) := by
  refine Asymptotics.IsBigO.of_bound (‖d‖ ^ (2 : ℕ)) ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  calc
    ‖(‖t • d‖ ^ (2 : ℕ))‖ = ‖t • d‖ ^ (2 : ℕ) := by
      rw [Real.norm_of_nonneg]
      positivity
    _ = (|t| * ‖d‖) ^ (2 : ℕ) := by
      rw [norm_smul, Real.norm_eq_abs]
    _ = ‖d‖ ^ (2 : ℕ) * ‖t ^ (2 : ℕ)‖ := by
      rw [mul_pow, sq_abs, Real.norm_eq_abs, abs_sq, mul_comm]
    _ ≤ _ := le_rfl

/-- On a line with direction `d`, the linear model scales by `t` and the quadratic model by `t²`. -/
private lemma line_model_apply
    (d : E) (t : ℝ) :
    f (x + t • d) -
        (f x
          + t * ⟪g, d⟫_ℝ
          + (1 / 2 : ℝ) * t ^ (2 : ℕ) * ⟪H d, d⟫_ℝ) =
      ((fun h : E ↦
          f (x + h) -
            (f x
              + ⟪g, h⟫_ℝ
              + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ))
        (t • d)) := by
  simp only
  have hg_line : ⟪g, t • d⟫_ℝ = t * ⟪g, d⟫_ℝ := by
    simpa using (real_inner_smul_right g d t)
  have hH_line : ⟪H (t • d), t • d⟫_ℝ = t ^ (2 : ℕ) * ⟪H d, d⟫_ℝ := by
    calc
      ⟪H (t • d), t • d⟫_ℝ = ⟪t • H d, t • d⟫_ℝ := by
        rw [ContinuousLinearMap.map_smul]
      _ = t * ⟪t • H d, d⟫_ℝ := by
        simpa using (real_inner_smul_right (t • H d) d t)
      _ = t * (t * ⟪H d, d⟫_ℝ) := by
        congr 1
        exact real_inner_smul_left (H d) d t
      _ = t ^ (2 : ℕ) * ⟪H d, d⟫_ℝ := by
        ring
  rw [hg_line, hH_line, mul_assoc]

/-- Restricting a second-order expansion to a line gives a scalar expansion with linear
coefficient `⟪g, d⟫_ℝ` and quadratic coefficient `⟪H d, d⟫_ℝ / 2`. -/
public theorem line_restriction
    (hExp : HasSecondOrderExpansionAt f g H x) :
    ∀ d : E,
      (fun t : ℝ ↦
        f (x + t • d) -
          (f x
            + t * ⟪g, d⟫_ℝ
            + (1 / 2 : ℝ) * t ^ (2 : ℕ) * ⟪H d, d⟫_ℝ)) =o[𝓝 (0 : ℝ)]
        fun t ↦ t ^ (2 : ℕ) := by
  intro d
  let line : ℝ → E := fun t ↦ t • d
  have hcont : Continuous line :=
    continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦ d)
  have hline : Filter.Tendsto line (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
    simpa only [line, zero_smul] using hcont.tendsto (0 : ℝ)
  have hcomp := hExp.comp_tendsto hline
  have hmain := hcomp.trans_isBigO (lineNormSquareQuadraticBound d)
  have hrewrite :
      (fun t : ℝ ↦
        f (x + t • d) -
          (f x
            + t * ⟪g, d⟫_ℝ
            + (1 / 2 : ℝ) * t ^ (2 : ℕ) * ⟪H d, d⟫_ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        ((fun h : E ↦
          f (x + h) -
            (f x
              + ⟪g, h⟫_ℝ
              + (1 / 2 : ℝ) * ⟪H h, h⟫_ℝ)) ∘ line) := by
    -- Rewrite the linear and quadratic terms on the line using bilinearity and linearity of `H`.
    refine Filter.Eventually.of_forall ?_
    intro t
    simpa [Function.comp_apply, line] using line_model_apply (f := f) (x := x)
      (g := g) (H := H) d t
  exact hrewrite.trans_isLittleO hmain

variable [CompleteSpace E] in
/-- A second-order expansion with coefficients `g` and `H` follows if the gradient is
genuine and continuous on a positive-radius ball about `x`, has value `g` at `x`,
and has Fréchet derivative `H` there. -/
public theorem of_local_gradient
    {r : ℝ} (hr : 0 < r)
    (hgrad_nhds : ∀ y ∈ Metric.ball x r, HasGradientAt f (∇ f y) y)
    (hcont_nhds : ContinuousOn (∇ f) (Metric.ball x r)) :
    (HasGradientAt f g x ∧
      HasFDerivAt (∇ f) H x) →
      HasSecondOrderExpansionAt f g H x := by
  rintro ⟨hg, hgrad⟩
  exact of_local_gradient_aux hr hgrad_nhds hcont_nhds hg hgrad

end HasSecondOrderExpansionAt

end
