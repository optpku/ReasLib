/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticRun
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on admissible stochastic prefixes

The constraint linearization error is the difference between the actual constraint
increment and its first-order prediction. Along a segment in the regularity region,
its norm is bounded by a constant times the squared step length. Model optimality
and the multiplier update give a perturbed stationarity identity with this error.

These estimates and gradient clipping propagate the prescribed step and multiplier
bounds along an admissible prefix. The uniform step bound also gives integrability
of each squared step.
-/

public section

open MeasureTheory
open scoped InnerProductSpace LALM NNReal

namespace LALM.StochasticRun.Trajectory

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*} {coeff : PositivePenaltyParameters Param}
variable {params : Param} {Q B b : ℕ+}

/-- The stochastic constraint linearization error is the
nonlinear increment minus its first-order prediction. -/
@[expose] noncomputable def constraintLinearizationError
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  c (run.point (k + 1) ω) - c (run.point k ω) -
    fderiv ℝ c (run.point k ω) (run.step k ω)

/-- The constraint linearization error is the actual constraint increment minus
the derivative applied to the step. -/
theorem constraintLinearizationError_def
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b) (k : ℕ) (ω : Ω) :
    run.constraintLinearizationError k ω =
      c (run.point (k + 1) ω) - c (run.point k ω) -
        fderiv ℝ c (run.point k ω) (run.step k ω) := rfl

/-- An admissible stochastic segment has quadratically
small constraint linearization error. -/
theorem norm_constraintLinearizationError_le
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hsegment : segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region) :
    ‖constraintLinearizationError run k ω‖ ≤
      linearizationConstant h * ‖run.step k ω‖ ^ 2 := by
  -- Apply the segmentwise Taylor estimate and identify the displacement by the update.
  have hremainder := norm_sub_sub_fderiv_le c h.constraintGradientLipschitz h.region
    (run.point k ω) (run.point (k + 1) ω)
    (fun _ hz ↦ h.differentiableAt_constraint hz)
    h.lipschitzOn_constraintFDeriv hsegment
  simpa only [constraintLinearizationError_def, run.point_succ, add_sub_cancel_left,
    linearizationConstant_def, NNReal.coe_div, NNReal.coe_ofNat] using hremainder

/-- Stochastic model optimality and the multiplier update
give the perturbed multiplier identity. -/
theorem perturbedMultiplierIdentity
    (run : Trajectory (coeff := coeff) h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    run.gradientEstimate k ω +
        EqualityConstrained.constraintGradient c (run.point k ω)
          (run.multiplier (k + 1) ω) +
        (PositivePenaltyParameters.proximal (self := coeff) params) • run.step k ω =
      PositivePenaltyParameters.penalty (self := coeff) params •
        EqualityConstrained.constraintGradient c (run.point k ω) (constraintLinearizationError run k ω) := by
  -- Normalize the run-facing estimator before rearranging the first-order equation.
  have hoptimal := LALM.stepModelWithGradientOptimality c
    (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
    (PositivePenaltyParameters.penalty (self := coeff) params)
    (PositivePenaltyParameters.proximal (self := coeff) params) (run.point k ω) (run.multiplier k ω)
    (run.step k ω) (run.minimizes_step k ω)
  rw [← run.gradientEstimate_apply] at hoptimal
  have hupdate :
      run.multiplier (k + 1) ω = run.multiplier k ω +
        (PositivePenaltyParameters.penalty (self := coeff) params) • c (run.point (k + 1) ω) :=
    run.multiplier_succ k ω
  have hmultiplierDecomposition :
      run.multiplier (k + 1) ω =
        run.multiplier k ω + (PositivePenaltyParameters.penalty (self := coeff) params) •
          (c (run.point k ω) + fderiv ℝ c (run.point k ω) (run.step k ω)) +
        (PositivePenaltyParameters.penalty (self := coeff) params) • constraintLinearizationError run k ω := by
    rw [hupdate, constraintLinearizationError_def]
    module
  rw [hmultiplierDecomposition, map_add, map_smul]
  linear_combination (norm := module) hoptimal

end LALM.StochasticRun.Trajectory

namespace LALM.StochasticRun.Trajectory

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : _root_.LALM.Parameters h x₀ multiplier₀} {Q B b : ℕ+}

/-- Bounded stochastic multipliers control the effective
multiplier in one pathwise normal equation. -/
lemma norm_effectiveMultiplier_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hMultiplier : ∀ j ≤ k, ‖run.multiplier j ω‖ ≤ params.multiplierBound) :
    ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ ≤
      3 * (params.multiplierBound : ℝ) := by
  cases k with
  | zero =>
      -- Initialization is controlled by the two defining parameter bounds.
      rw [run.multiplier_zero, run.point_zero]
      calc
        ‖multiplier₀ + (params.rho : ℝ) • c x₀‖ ≤
            ‖multiplier₀‖ + ‖(params.rho : ℝ) • c x₀‖ := norm_add_le _ _
        _ = ‖multiplier₀‖ + params.rho * ‖c x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
          rw [abs_of_pos hρ]
        _ ≤ 3 * params.multiplierBound := by
          have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
          linarith [params.norm_multiplier₀_le, params.initialResidual_le]
  | succ k =>
      -- The update rewrites the effective multiplier as `2 λ_(k+1) - λ_k`.
      have hupdate :
          run.multiplier (k + 1) ω = run.multiplier k ω +
            (params.rho : ℝ) • c (run.point (k + 1) ω) :=
        run.multiplier_succ k ω
      have heffective :
          run.multiplier (k + 1) ω +
              (params.rho : ℝ) • c (run.point (k + 1) ω) =
            (2 : ℝ) • run.multiplier (k + 1) ω - run.multiplier k ω := by
        rw [hupdate]
        simp only [two_smul]
        abel
      rw [heffective]
      calc
        ‖(2 : ℝ) • run.multiplier (k + 1) ω - run.multiplier k ω‖ ≤
            ‖(2 : ℝ) • run.multiplier (k + 1) ω‖ +
              ‖run.multiplier k ω‖ := norm_sub_le _ _
        _ = 2 * ‖run.multiplier (k + 1) ω‖ + ‖run.multiplier k ω‖ := by
          rw [norm_smul, Real.norm_ofNat]
        _ ≤ 3 * params.multiplierBound := by
          have hnext := hMultiplier (k + 1) (Nat.le_refl _)
          have hprevious := hMultiplier k (Nat.le_succ k)
          have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
          linarith

/-- Regularity, clipping, and an effective-multiplier
bound control one stochastic primal step. -/
lemma norm_step_le_of_norm_effectiveMultiplier_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) (hx : run.point k ω ∈ h.region)
    (heffective :
      ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ ≤
        3 * params.multiplierBound) :
    ‖run.step k ω‖ ≤ params.delta := by
  -- Rearrange stochastic model optimality into the damped normal equation.
  have hoptimal := LALM.stepModelWithGradientOptimality c
    (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
    params.rho params.beta (run.point k ω) (run.multiplier k ω)
    (run.step k ω) (run.minimizes_step k ω)
  rw [← run.gradientEstimate_apply] at hoptimal
  have hequation :
      (params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • (fderiv ℝ c (run.point k ω)).adjoint
            (fderiv ℝ c (run.point k ω) (run.step k ω)) =
        -run.gradientEstimate k ω -
          (fderiv ℝ c (run.point k ω)).adjoint
            (run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)) := by
    simp only [EqualityConstrained.constraintGradient_def, map_add, map_smul] at hoptimal ⊢
    linear_combination (norm := module) hoptimal
  have hβ : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hρ : 0 ≤ (params.rho : ℝ) := params.spec.1.2.2.1.le
  have hestimate := ContinuousLinearMap.norm_le_of_dampedNormalEquation
    (fderiv ℝ c (run.point k ω)) hβ hρ h.licqModulus_pos
    (h.licqLowerBound (run.point k ω) hx) (run.step k ω)
    (run.gradientEstimate k ω)
    (run.multiplier k ω + params.rho • c (run.point k ω)) hequation
  -- Clipping supplies the objective-gradient bound required by the parameter choice.
  have hgradient : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
    rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
    exact SPIDER.norm_clip_le h.gradientBound _
  have hoperator :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ ≤
        h.constraintGradientBound := by
    simpa only [EqualityConstrained.constraintGradient_def] using
      h.norm_constraintGradient_le (run.point k ω) hx
  have hdenom :
      0 < (params.beta : ℝ) + params.rho * (h.licqModulus : ℝ) ^ 2 := by
    exact add_pos_of_pos_of_nonneg hβ
      (mul_nonneg hρ (sq_nonneg (h.licqModulus : ℝ)))
  have hgradientTerm :
      ‖run.gradientEstimate k ω‖ / params.beta ≤ h.gradientBound / params.beta :=
    (div_le_div_iff_of_pos_right hβ).2 hgradient
  have hproduct :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ *
          ‖run.multiplier k ω + params.rho • c (run.point k ω)‖ ≤
        h.constraintGradientBound * (3 * params.multiplierBound) :=
    mul_le_mul hoperator heffective (norm_nonneg _)
      (NNReal.coe_nonneg h.constraintGradientBound)
  have hconstraintTerm :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ *
          ‖run.multiplier k ω + params.rho • c (run.point k ω)‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) ≤
        3 * h.constraintGradientBound * params.multiplierBound /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := by
    rw [div_le_div_iff_of_pos_right hdenom]
    nlinarith
  calc
    ‖run.step k ω‖ ≤
        ‖run.gradientEstimate k ω‖ / params.beta +
          ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k ω))‖ *
            ‖run.multiplier k ω + params.rho • c (run.point k ω)‖ /
              (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := hestimate
    _ ≤ h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) :=
      add_le_add hgradientTerm hconstraintTerm
    _ ≤ params.delta := params.comparisonBound_le

/-- An admissible bounded stochastic step propagates the
pathwise multiplier bound through one iteration. -/
lemma norm_multiplier_succ_le_of_norm_step_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hsegment : segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hstep : ‖run.step k ω‖ ≤ params.delta) :
    ‖run.multiplier (k + 1) ω‖ ≤ params.multiplierBound := by
  -- LICQ converts the perturbed multiplier identity into a scalar norm estimate.
  have hx : run.point k ω ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hidentity :
      EqualityConstrained.constraintGradient c (run.point k ω)
          (run.multiplier (k + 1) ω) =
        -run.gradientEstimate k ω - (params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω) := by
    have hperturbed := perturbedMultiplierIdentity run k ω
    simp only [Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta] at hperturbed
    linear_combination (norm := module) hperturbed
  have hstepSq : ‖run.step k ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have herror := norm_constraintLinearizationError_le run k ω hsegment
  have herrorBound :
      ‖constraintLinearizationError run k ω‖ ≤
        linearizationConstant h * (params.delta : ℝ) ^ 2 :=
    herror.trans (mul_le_mul_of_nonneg_left hstepSq (NNReal.coe_nonneg _))
  have hgradient : ‖run.gradientEstimate k ω‖ ≤ h.gradientBound := by
    rw [run.gradientEstimate_apply, SPIDER.estimate_apply]
    exact SPIDER.norm_clip_le h.gradientBound _
  have hoperator := h.norm_constraintGradient_le (run.point k ω) hx
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hβ : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hperturbation :
      ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
          (constraintLinearizationError run k ω)‖ ≤
        params.rho * h.constraintGradientBound * linearizationConstant h *
          (params.delta : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    calc
      params.rho * ‖EqualityConstrained.constraintGradient c (run.point k ω)
          (constraintLinearizationError run k ω)‖ ≤
          params.rho *
            (‖EqualityConstrained.constraintGradient c (run.point k ω)‖ *
              ‖constraintLinearizationError run k ω‖) :=
        mul_le_mul_of_nonneg_left
          ((EqualityConstrained.constraintGradient c (run.point k ω)).le_opNorm
            (constraintLinearizationError run k ω)) hρ.le
      _ ≤ params.rho *
          (h.constraintGradientBound *
            (linearizationConstant h * (params.delta : ℝ) ^ 2)) := by
        gcongr
      _ = params.rho * h.constraintGradientBound * linearizationConstant h *
          (params.delta : ℝ) ^ 2 := by ring
  have hnormalBound :
      ‖EqualityConstrained.constraintGradient c (run.point k ω)
          (run.multiplier (k + 1) ω)‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * linearizationConstant h *
            (params.delta : ℝ) ^ 2 := by
    rw [hidentity]
    calc
      ‖-run.gradientEstimate k ω - params.beta • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω)‖ ≤
          ‖-run.gradientEstimate k ω - params.beta • run.step k ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ := norm_add_le _ _
      _ ≤ (‖run.gradientEstimate k ω‖ + params.beta * ‖run.step k ω‖) +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ := by
        gcongr
        calc
          ‖-run.gradientEstimate k ω - (params.beta : ℝ) • run.step k ω‖ ≤
              ‖-run.gradientEstimate k ω‖ +
                ‖(params.beta : ℝ) • run.step k ω‖ := norm_sub_le _ _
          _ = ‖run.gradientEstimate k ω‖ + params.beta * ‖run.step k ω‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      _ ≤ h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * linearizationConstant h *
            (params.delta : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hstep hβ.le]
  have hlicq := h.licqLowerBound (run.point k ω) hx (run.multiplier (k + 1) ω)
  have hscaled :
      (h.licqModulus : ℝ) * ‖run.multiplier (k + 1) ω‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * linearizationConstant h *
            (params.delta : ℝ) ^ 2 := hlicq.trans hnormalBound
  have hquotient :
      ‖run.multiplier (k + 1) ω‖ ≤
        (h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * linearizationConstant h *
            (params.delta : ℝ) ^ 2) / h.licqModulus := by
    rw [le_div_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)]
    simpa only [mul_comm] using hscaled
  exact hquotient.trans params.parameterBound_le

/-- Stochastic prefix admissibility propagates pathwise
step and multiplier bounds simultaneously. -/
theorem admissiblePrefix_bounds
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (N : ℕ) (h_admissible : run.IsAdmissiblePrefix N) :
    (∀ k < N, ∀ ω, ‖run.step k ω‖ ≤ params.delta) ∧
      (∀ k ≤ N, ∀ ω, ‖run.multiplier k ω‖ ≤ params.multiplierBound) := by
  -- Induct on completed iterations while carrying both mutually supporting bounds.
  induction N with
  | zero =>
      constructor
      · intro k hk
        omega
      · intro k hk ω
        have hkzero : k = 0 := by omega
        subst k
        rw [run.multiplier_zero]
        exact params.norm_multiplier₀_le
  | succ N ih =>
      have hsegments := (run.isAdmissiblePrefix_iff (N + 1)).1 h_admissible
      have hprefix : run.IsAdmissiblePrefix N :=
        (run.isAdmissiblePrefix_iff N).2 fun j hj ω ↦
          hsegments j (Nat.lt_succ_of_lt hj) ω
      have hbounds := ih hprefix
      have hnewStep (ω : Ω) : ‖run.step N ω‖ ≤ params.delta := by
        have hsegment := hsegments N (Nat.lt_succ_self N) ω
        have hx : run.point N ω ∈ h.region :=
          hsegment (left_mem_segment ℝ _ _)
        have heffective := norm_effectiveMultiplier_le run N ω
          (fun j hj ↦ hbounds.2 j hj ω)
        exact norm_step_le_of_norm_effectiveMultiplier_le run N ω hx heffective
      have hnewMultiplier (ω : Ω) :
          ‖run.multiplier (N + 1) ω‖ ≤ params.multiplierBound := by
        exact norm_multiplier_succ_le_of_norm_step_le run N ω
          (hsegments N (Nat.lt_succ_self N) ω) (hnewStep ω)
      constructor
      · intro k hk ω
        by_cases hkold : k < N
        · exact hbounds.1 k hkold ω
        · have hkeq : k = N := by omega
          simpa only [hkeq] using hnewStep ω
      · intro k hk ω
        by_cases hkold : k ≤ N
        · exact hbounds.2 k hkold ω
        · have hkeq : k = N + 1 := by omega
          simpa only [hkeq] using hnewMultiplier ω

/-- The squared primal step at every index of an
admissible finite prefix is integrable. -/
theorem integrable_step_sq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {K k : ℕ} (h_admissible : run.IsAdmissiblePrefix K) (hk : k < K) :
    Integrable (fun ω ↦ ‖run.step k ω‖ ^ 2) ℙ := by
  have hsquareMeasurable :
      AEStronglyMeasurable (fun ω ↦ ‖run.step k ω‖ ^ 2) ℙ :=
    ((run.aemeasurable_step k).norm.pow_const 2).aestronglyMeasurable
  have hbound (ω : Ω) :
      ‖(‖run.step k ω‖ ^ 2 : ℝ)‖ ≤ (params.delta : ℝ) ^ 2 := by
    have hstep := (admissiblePrefix_bounds run K h_admissible).1 k hk ω
    have hsquare :=
      (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg params.delta)).2 hstep
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsquare
  exact Integrable.mono' (integrable_const _) hsquareMeasurable
    (ae_of_all ℙ hbound)

end LALM.StochasticRun.Trajectory

end
