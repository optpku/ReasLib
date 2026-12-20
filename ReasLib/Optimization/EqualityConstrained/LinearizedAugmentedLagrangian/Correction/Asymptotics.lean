/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.KKT
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import ReasLib.Analysis.InnerProductSpace.OperatorBounds

/-!
# Local asymptotics of the second-order correction

For twice continuously differentiable data near a Karush–Kuhn–Tucker pair,
the minimizing base step is bounded in norm by a constant times the
distance to the pair. The constraint linearization error is quadratic in
the base step, and local linear independence of the constraint gradients
bounds the correction by this error.

The corrected primal and multiplier update differs from the base update
by a term quadratic in the distance to the pair. The Fréchet derivative
of the difference vanishes there, and the two `fderiv` values agree.
-/

public section

open Filter
open scoped ContDiff InnerProductSpace NNReal

namespace LALM.Correction

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {rho beta : NNRealˣ}
variable {xStar : EuclideanSpace ℝ (Fin n)}
variable {multiplierStar : EuclideanSpace ℝ (Fin m)}
variable {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
  EuclideanSpace ℝ (Fin n)}

/-- One is at most two as an extended natural number. -/
private lemma one_le_two_enat : (1 : ℕ∞ω) ≤ 2 := by
  norm_num

/-- Taking one derivative from class two leaves class one. -/
private lemma one_add_one_le_two_enat : (1 : ℕ∞ω) + 1 ≤ 2 := by
  norm_num

/-- Two is nonzero as an extended natural number. -/
private lemma two_ne_zero_enat : (2 : ℕ∞ω) ≠ 0 := by
  norm_num

/-- The natural number one is strictly less than two. -/
private lemma one_lt_two_nat : (1 : ℕ) < 2 := by
  norm_num

/-- The natural number two is nonzero. -/
private lemma two_ne_zero_nat : (2 : ℕ) ≠ 0 := by
  norm_num

/-- For a twice continuously differentiable objective and constraint map, the zero-step
model gradient is first order in the distance from a KKT pair. -/
lemma stepModelGradient_zero_isBigO
    (hf : ContDiff ℝ 2 f) (hc : ContDiff ℝ 2 c)
    (h_kkt : KKT.IsPair f c xStar multiplierStar) :
    (fun y ↦ LALM.stepModelGradient f c (rho : ℝ) (beta : ℝ) y.1 y.2 0) =O[
        nhds (xStar, multiplierStar)]
      (fun y ↦ ‖y - (xStar, multiplierStar)‖) := by
  -- The objective gradient and constraint-gradient operator inherit one
  -- derivative from the two derivatives of `f` and `c`.
  have h_fderiv : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right one_add_one_le_two_enat
  have h_cderiv : ContDiff ℝ 1 (fderiv ℝ c) :=
    hc.fderiv_right one_add_one_le_two_enat
  have h_gradient : ContDiff ℝ 1 (gradient f) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      h_fderiv
  have h_constraintGradient :
      ContDiff ℝ 1 (EqualityConstrained.constraintGradient c) :=
    EqualityConstrained.contDiff_constraintGradient_of_fderiv h_cderiv
  have h_modelGradientExplicit : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gradient f y.1 + EqualityConstrained.constraintGradient c y.1
          (y.2 + (rho : ℝ) • c y.1)) := by
    exact (h_gradient.comp contDiff_fst).add
      ((h_constraintGradient.comp contDiff_fst).clm_apply
        (contDiff_snd.add (ContDiff.const_smul (rho : ℝ)
          ((hc.of_le one_le_two_enat).comp contDiff_fst))))
  -- At the reference pair, KKT stationarity and feasibility make this smooth
  -- model-gradient map vanish.
  obtain ⟨h_stationarity, h_feasibility⟩ :=
    (KKT.isPair_iff f c xStar multiplierStar).mp h_kkt
  have h_vanish :
      LALM.stepModelGradient f c (rho : ℝ) (beta : ℝ)
        xStar multiplierStar 0 = 0 := by
    rw [LALM.stepModelGradient_zero_eq, h_feasibility, smul_zero, add_zero]
    simpa only [KKT.stationarity_def] using h_stationarity
  -- Differentiability gives the first-order Big-O estimate; normalize its
  -- right side to the scalar distance used by the statement.
  have h_linear := (h_modelGradientExplicit.differentiable_one
    (xStar, multiplierStar)).isBigO_sub.norm_right
  refine h_linear.congr_left fun y ↦ ?_
  rw [← LALM.stepModelGradient_zero_eq f c (rho : ℝ) (beta : ℝ) y.1 y.2,
    ← LALM.stepModelGradient_zero_eq f c (rho : ℝ) (beta : ℝ) xStar multiplierStar,
    h_vanish, sub_zero]

/-- A twice continuously differentiable constraint map has a quadratic linearization
residual along base points converging to a fixed point and steps converging to zero. -/
lemma residual_isBigO_sq
    {alpha : Type*} {l : Filter alpha}
    {x q : alpha → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ 2 c)
    (h_x : Tendsto x l (nhds xStar)) (h_q : Tendsto q l (nhds 0)) :
    (fun a ↦ residual c (x a) (q a)) =O[l] (fun a ↦ ‖q a‖ ^ 2) := by
  -- A first derivative of `c` is locally Lipschitz because `c` is `C²`.
  have h_cderiv : ContDiff ℝ 1 (fderiv ℝ c) :=
    hc.fderiv_right one_add_one_le_two_enat
  obtain ⟨K, s, h_s, h_lipschitz⟩ :=
    (h_cderiv.contDiffAt (x := xStar)).exists_lipschitzOnWith
  obtain ⟨epsilon, h_epsilon, h_ball⟩ := Metric.mem_nhds_iff.mp h_s
  have h_trial : Tendsto (fun a ↦ trialPoint (x a) (q a)) l (nhds xStar) := by
    simpa only [trialPoint_def, add_zero] using h_x.add h_q
  have h_x_ball : ∀ᶠ a in l, x a ∈ Metric.ball xStar epsilon :=
    h_x (Metric.ball_mem_nhds xStar h_epsilon)
  have h_trial_ball :
      ∀ᶠ a in l, trialPoint (x a) (q a) ∈ Metric.ball xStar epsilon :=
    h_trial (Metric.ball_mem_nhds xStar h_epsilon)
  have h_differentiable : Differentiable ℝ c :=
    hc.differentiable two_ne_zero_enat
  -- Eventually both endpoints lie in one convex ball on which the Taylor
  -- remainder estimate uses the locally Lipschitz derivative.
  apply Asymptotics.IsBigO.of_bound ((K : ℝ) / 2)
  filter_upwards [h_x_ball, h_trial_ball] with a hxa htriala
  have h_segment : segment ℝ (x a) (trialPoint (x a) (q a)) ⊆ s :=
    ((convex_ball xStar epsilon).segment_subset hxa htriala).trans h_ball
  have h_remainder := LALM.norm_sub_sub_fderiv_le c K s
    (x a) (trialPoint (x a) (q a)) (fun z _ ↦ h_differentiable z)
    h_lipschitz h_segment
  simpa only [residual_def, trialPoint_def, add_sub_cancel_left,
    Real.norm_of_nonneg (sq_nonneg ‖q a‖)] using h_remainder

/-- For a continuously differentiable constraint map with an injective constraint gradient
at the limit, the correction is Big-O of the residual along convergent base points and
vanishing steps. -/
lemma step_isBigO_residual_of_licq
    {alpha : Type*} {l : Filter alpha}
    {x q : alpha → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ 1 c)
    (h_injective : Function.Injective
      (EqualityConstrained.constraintGradient c xStar))
    (h_x : Tendsto x l (nhds xStar)) (h_q : Tendsto q l (nhds 0)) :
    (fun a ↦ step c (x a) (q a)) =O[l]
      (fun a ↦ residual c (x a) (q a)) := by
  -- Move the uniform LICQ lower bound to the trial points where the Gram
  -- correction is evaluated.
  have h_trial : Tendsto (fun a ↦ trialPoint (x a) (q a)) l (nhds xStar) := by
    simpa only [trialPoint_def, add_zero] using h_x.add h_q
  obtain ⟨kappa, h_kappa, h_lower⟩ :=
    EqualityConstrained.constraintGradient_lowerBound_eventually hc h_injective h_trial
  apply Asymptotics.IsBigO.of_bound kappa⁻¹
  filter_upwards [h_lower] with a ha
  let z := trialPoint (x a) (q a)
  let v := gramInverse c z (residual c (x a) (q a))
  have h_gradientInjective : Function.Injective
      (EqualityConstrained.constraintGradient c z) := by
    intro u w huw
    have h_zero : EqualityConstrained.constraintGradient c z (u - w) = 0 := by
      rw [map_sub, huw, sub_self]
    have h_bound := ha (u - w)
    rw [h_zero, norm_zero] at h_bound
    have h_normZero : ‖u - w‖ = 0 := by
      nlinarith [norm_nonneg (u - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h_normZero)
  have h_gram :
      (EqualityConstrained.constraintGradient c z).adjoint
          (EqualityConstrained.constraintGradient c z v) =
        residual c (x a) (q a) := by
    simpa only [v, gram_def, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
      comp_gramInverse_of_injective z h_gradientInjective (residual c (x a) (q a))
  have h_bound :=
    (EqualityConstrained.constraintGradient c z).norm_apply_le_norm_adjoint_apply_div
      kappa v h_kappa (ha v)
  rw [h_gram, div_eq_inv_mul] at h_bound
  simpa only [step_def, norm_neg, z, v] using h_bound

section

variable (hf : ContDiff ℝ 2 f) (hc : ContDiff ℝ 2 c)
variable (h_kkt : KKT.IsPair f c xStar multiplierStar)
variable (h_licq : ∀ᶠ x in nhds xStar,
  Function.Injective (EqualityConstrained.constraintGradient c x))
variable (h_minimizes : ∀ᶠ y in nhds (xStar, multiplierStar),
  IsMinOn (LALM.stepModel f c rho beta y.1 y.2) Set.univ (p y))

include hf hc h_kkt h_minimizes in
/-- For a twice continuously differentiable objective and constraint map, a step selection
that eventually minimizes the base model is first order in the distance from a KKT pair. -/
theorem baseStep_isBigO :
    p =O[nhds (xStar, multiplierStar)]
      (fun y ↦ ‖y - (xStar, multiplierStar)‖) := by
  -- Apply the minimizer coercivity estimate throughout the eventual
  -- minimization neighborhood.
  have h_rho : (0 : ℝ) ≤ rho := by positivity
  have h_beta : (0 : ℝ) < beta :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 beta.ne_zero)
  have h_minimizerBound :
      p =O[nhds (xStar, multiplierStar)]
        (fun y ↦ LALM.stepModelGradient f c (rho : ℝ) (beta : ℝ) y.1 y.2 0) := by
    apply Asymptotics.IsBigO.of_bound (beta : ℝ)⁻¹
    filter_upwards [h_minimizes] with y hy
    exact LALM.norm_minimizer_le_inv_mul_norm_stepModelGradient_zero
      f c rho beta y.1 y.2 (p y) h_rho h_beta hy
  -- Smooth KKT vanishing controls the zero-step gradient by the state error.
  exact h_minimizerBound.trans (stepModelGradient_zero_isBigO hf hc h_kkt)

include hc h_licq in
/-- With a twice continuously differentiable constraint map and eventual LICQ near the
reference point, the correction for a vanishing base step is quadratic in its norm. -/
theorem step_isBigO_sq
    (h_step : Tendsto p (nhds (xStar, multiplierStar)) (nhds 0)) :
    (fun y ↦ step c y.1 (p y)) =O[nhds (xStar, multiplierStar)]
      (fun y ↦ ‖p y‖ ^ 2) := by
  -- LICQ at the reference point follows from the eventual neighborhood
  -- hypothesis, and the first projection converges to the primal reference.
  have h_injective : Function.Injective
      (EqualityConstrained.constraintGradient c xStar) :=
    mem_of_mem_nhds h_licq
  have h_fst : Tendsto
      (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ y.1)
      (nhds (xStar, multiplierStar)) (nhds xStar) := continuousAt_fst
  have h_correctionToResidual := step_isBigO_residual_of_licq
    (hc.of_le one_le_two_enat) h_injective h_fst h_step
  -- Compose the stable-LICQ estimate with the quadratic Taylor remainder.
  exact h_correctionToResidual.trans
    (residual_isBigO_sq hc h_fst h_step)

include hf hc h_kkt h_licq h_minimizes in
/-- Near a KKT pair for a twice continuously differentiable problem with eventual LICQ, the
correction is quadratic in the norm of an eventually minimizing base step. -/
theorem step_isBigO_sq_of_minimizes :
    (fun y ↦ step c y.1 (p y)) =O[nhds (xStar, multiplierStar)]
      (fun y ↦ ‖p y‖ ^ 2) := by
  -- The first-order base-step estimate forces the selected step to vanish at
  -- the KKT pair.
  have h_distanceTendsto : Tendsto
      (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖y - (xStar, multiplierStar)‖)
      (nhds (xStar, multiplierStar)) (nhds 0) := by
    have h_const : ContinuousAt
        (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (xStar, multiplierStar)) (xStar, multiplierStar) := continuousAt_const
    have h_subTendsto : Tendsto
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          y - (xStar, multiplierStar))
        (nhds (xStar, multiplierStar))
        (nhds ((xStar, multiplierStar) - (xStar, multiplierStar))) :=
      (continuousAt_id : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ y)
        (xStar, multiplierStar)).sub h_const
    simpa only [sub_self, norm_zero] using h_subTendsto.norm
  have h_stepTendsto : Tendsto p (nhds (xStar, multiplierStar)) (nhds 0) :=
    (baseStep_isBigO hf hc h_kkt h_minimizes).trans_tendsto h_distanceTendsto
  -- Feed that convergence into the primitive quadratic-correction theorem.
  exact step_isBigO_sq hc h_licq h_stepTendsto

include hf hc h_kkt h_licq h_minimizes in
/-- With twice continuously differentiable problem data, eventual LICQ and eventual model
minimization, the corrected and base updates differ by a term quadratic in the distance
from the KKT pair. -/
theorem correctedUpdate_sub_baseUpdate_isBigO_sq :
    (correctedUpdate c rho p - baseUpdate c rho p) =O[nhds (xStar, multiplierStar)]
      (fun y ↦ ‖y - (xStar, multiplierStar)‖ ^ 2) := by
  -- Square the first-order base-step bound, then compose it with the
  -- quadratic correction estimate.
  have h_base := baseStep_isBigO hf hc h_kkt h_minimizes
  have h_correction := step_isBigO_sq_of_minimizes
    hf hc h_kkt h_licq h_minimizes
  have h_correctionDistance :
      (fun y ↦ step c y.1 (p y)) =O[nhds (xStar, multiplierStar)]
        (fun y ↦ ‖y - (xStar, multiplierStar)‖ ^ 2) :=
    h_correction.trans (h_base.norm_left.pow 2)
  have h_distanceTendsto : Tendsto
      (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖y - (xStar, multiplierStar)‖)
      (nhds (xStar, multiplierStar)) (nhds 0) := by
    have h_const : ContinuousAt
        (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (xStar, multiplierStar)) (xStar, multiplierStar) := continuousAt_const
    have h_subTendsto : Tendsto
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          y - (xStar, multiplierStar))
        (nhds (xStar, multiplierStar))
        (nhds ((xStar, multiplierStar) - (xStar, multiplierStar))) :=
      (continuousAt_id : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ y)
        (xStar, multiplierStar)).sub h_const
    simpa only [sub_self, norm_zero] using h_subTendsto.norm
  have h_distanceSqTendsto : Tendsto
      (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖y - (xStar, multiplierStar)‖ ^ 2)
      (nhds (xStar, multiplierStar)) (nhds 0) := by
    simpa only [zero_pow two_ne_zero_nat] using h_distanceTendsto.pow 2
  have h_correctionTendsto : Tendsto
      (fun y ↦ step c y.1 (p y)) (nhds (xStar, multiplierStar)) (nhds 0) :=
    h_correctionDistance.trans_tendsto h_distanceSqTendsto
  have h_stepTendsto : Tendsto p (nhds (xStar, multiplierStar)) (nhds 0) :=
    h_base.trans_tendsto h_distanceTendsto
  have h_trialTendsto : Tendsto
      (fun y ↦ trialPoint y.1 (p y)) (nhds (xStar, multiplierStar)) (nhds xStar) := by
    simpa only [trialPoint_def, add_zero] using
      (continuous_fst.tendsto (xStar, multiplierStar)).add h_stepTendsto
  have h_nextTendsto : Tendsto
      (fun y ↦ nextPoint c y.1 (p y)) (nhds (xStar, multiplierStar)) (nhds xStar) := by
    simpa only [nextPoint_def, add_zero] using h_trialTendsto.add h_correctionTendsto
  -- Strict differentiability of `c` controls its increment between the trial
  -- and corrected points by the primal correction.
  have h_pointPairTendsto : Tendsto
      (fun y ↦ (nextPoint c y.1 (p y), trialPoint y.1 (p y)))
      (nhds (xStar, multiplierStar)) (nhds (xStar, xStar)) :=
    h_nextTendsto.prodMk_nhds h_trialTendsto
  have h_constraintDifferenceRaw :=
    (hc.contDiffAt.hasStrictFDerivAt two_ne_zero_enat).isBigO_sub.comp_tendsto
      h_pointPairTendsto
  have h_constraintDifference :
      (fun y ↦ c (nextPoint c y.1 (p y)) - c (trialPoint y.1 (p y))) =O[
        nhds (xStar, multiplierStar)]
        (fun y ↦ step c y.1 (p y)) := by
    refine h_constraintDifferenceRaw.congr ?_ ?_
    · intro y
      rfl
    · intro y
      simp only [Function.comp_apply, nextPoint_def, add_sub_cancel_left]
  have h_multiplierDistance :
      (fun y ↦ (rho : ℝ) •
        (c (nextPoint c y.1 (p y)) - c (trialPoint y.1 (p y)))) =O[
          nhds (xStar, multiplierStar)]
        (fun y ↦ ‖y - (xStar, multiplierStar)‖ ^ 2) := by
    refine ((h_constraintDifference.trans h_correctionDistance).const_smul_left
      (rho : ℝ)).congr_left ?_
    intro y
    rfl
  -- Assemble the two components through the stable pointwise update interface.
  have h_product := h_correctionDistance.prod_left h_multiplierDistance
  exact h_product.congr_left fun y ↦
    (correctedUpdate_sub_baseUpdate_apply c rho p y).symm

include hf hc h_kkt h_licq h_minimizes in
/-- With twice continuously differentiable problem data, eventual LICQ and eventual model
minimization, the corrected and base updates have the same Fréchet derivative at the
KKT pair. -/
theorem fderiv_correctedUpdate_eq_baseUpdate :
    fderiv ℝ (correctedUpdate c rho p) (xStar, multiplierStar) =
      fderiv ℝ (baseUpdate c rho p) (xStar, multiplierStar) := by
  -- The quadratic update difference has zero Fréchet derivative at the KKT
  -- pair, independently of whether either update is itself differentiable.
  have h_differenceDerivative : HasFDerivAt
      (correctedUpdate c rho p - baseUpdate c rho p)
      (0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (xStar, multiplierStar) :=
    (correctedUpdate_sub_baseUpdate_isBigO_sq
      hf hc h_kkt h_licq h_minimizes).hasFDerivAt one_lt_two_nat
  by_cases h_baseDifferentiable :
      DifferentiableAt ℝ (baseUpdate c rho p) (xStar, multiplierStar)
  · -- Adding the differentiable base update back to the zero-derivative
    -- difference identifies the derivative of the corrected update.
    have h_sum := h_differenceDerivative.add h_baseDifferentiable.hasFDerivAt
    have h_functionPointwise : ∀ y,
        correctedUpdate c rho p y =
          ((correctedUpdate c rho p - baseUpdate c rho p) + baseUpdate c rho p) y := by
      intro y
      simp
    have h_functionEq : correctedUpdate c rho p =ᶠ[nhds (xStar, multiplierStar)]
        (correctedUpdate c rho p - baseUpdate c rho p) + baseUpdate c rho p :=
      Filter.Eventually.of_forall h_functionPointwise
    have h_correctedDerivative : HasFDerivAt (correctedUpdate c rho p)
        (fderiv ℝ (baseUpdate c rho p) (xStar, multiplierStar))
        (xStar, multiplierStar) := by
      simpa only [zero_add] using h_sum.congr_of_eventuallyEq h_functionEq
    exact h_correctedDerivative.fderiv
  · -- If the corrected update were differentiable, subtracting the already
    -- differentiable difference would make the base update differentiable.
    have h_correctedNotDifferentiable :
        ¬DifferentiableAt ℝ (correctedUpdate c rho p) (xStar, multiplierStar) := by
      intro h_correctedDifferentiable
      have h_sub := h_correctedDifferentiable.sub h_differenceDerivative.differentiableAt
      have h_functionPointwise : ∀ y,
          baseUpdate c rho p y =
            (correctedUpdate c rho p -
              (correctedUpdate c rho p - baseUpdate c rho p)) y := by
        intro y
        simp
      have h_functionEq : baseUpdate c rho p =ᶠ[nhds (xStar, multiplierStar)]
          correctedUpdate c rho p -
            (correctedUpdate c rho p - baseUpdate c rho p) :=
        Filter.Eventually.of_forall h_functionPointwise
      exact h_baseDifferentiable (h_sub.congr_of_eventuallyEq h_functionEq)
    rw [fderiv_zero_of_not_differentiableAt h_correctedNotDifferentiable,
      fderiv_zero_of_not_differentiableAt h_baseDifferentiable]

end

end LALM.Correction
