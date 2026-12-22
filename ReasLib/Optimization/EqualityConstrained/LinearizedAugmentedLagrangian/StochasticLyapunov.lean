/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Lyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticRun

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticPrefixBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunLocalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise Lyapunov descent for stochastic linearized augmented Lagrangian runs

The potential adds a weighted squared preceding primal step to the augmented
Lagrangian. On regular segments with bounded steps and multipliers, the one-step
estimate subtracts a multiple of the current squared step and adds a multiple of
the current and preceding squared gradient estimation errors.

Initial and lower bounds on the potential let the descent estimate telescope over
an admissible prefix. The resulting bound on the sum of squared steps consists of
an initial allowance and a term proportional to the accumulated squared errors.
-/

public section

open MeasureTheory
open scoped LALM

namespace LALM.StochasticRun.Trajectory

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {Param : Type*} [coeff : PositivePenaltyParameters Param]
variable {params : Param} {Q B b : ℕ+}

/-- The stochastic NR-LALM Lyapunov value on the sample path `ω` adds a weighted
squared preceding step to the augmented Lagrangian at iteration `k`. -/
@[expose] noncomputable def pathwiseLyapunov
    (run : Trajectory h oracle P x₀ multiplier₀ params Q B b)
    (delta multiplierBound : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  stepCorrectedPotential
    (fun i ↦ ℒ[f, c; PositivePenaltyParameters.penalty params](run.point i ω, run.multiplier i ω))
    (fun i ↦ run.step i ω)
    (_root_.LALM.multiplierPrimalConstant h delta (PositivePenaltyParameters.proximal params)
      (PositivePenaltyParameters.penalty params) multiplierBound /
        PositivePenaltyParameters.penalty params) k

/-- The pathwise potential is the augmented Lagrangian plus the squared norm of
the step at `k - 1` weighted by the multiplier-primal constant divided by the penalty. -/
theorem pathwiseLyapunov_def
    (run : Trajectory h oracle P x₀ multiplier₀ params Q B b)
    (delta multiplierBound : ℝ) (k : ℕ) (ω : Ω) :
    run.pathwiseLyapunov delta multiplierBound k ω =
      ℒ[f, c; PositivePenaltyParameters.penalty params](run.point k ω, run.multiplier k ω) +
        (_root_.LALM.multiplierPrimalConstant h delta (PositivePenaltyParameters.proximal params)
          (PositivePenaltyParameters.penalty params) multiplierBound /
            PositivePenaltyParameters.penalty params) * ‖run.step (k - 1) ω‖ ^ 2 := rfl

end LALM.StochasticRun.Trajectory

open scoped InnerProductSpace NNReal

namespace LALM.Base

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)} {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The coefficient of the consecutive squared gradient errors in stochastic Lyapunov descent. -/
@[expose] noncomputable def lyapunovErrorConstant (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  stochasticLyapunovErrorConstant params.beta params.rho (multiplierErrorConstant h)

/-- The Lyapunov error coefficient is the sum of the proximal and multiplier error weights. -/
theorem lyapunovErrorConstant_def (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    lyapunovErrorConstant h params =
      2 / params.beta + multiplierErrorConstant h / params.rho := rfl

/-- The accumulated step-square allowance from the initial potential and a uniform lower bound. -/
@[expose] noncomputable def initialStepBound (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  initialStepBudget params.delta params.beta (initialPotentialBound h params)
    (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)

/-- The initial allowance is the squared step radius plus four times the potential gap
divided by the proximal parameter. -/
theorem initialStepBound_def (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    initialStepBound h params = params.delta ^ 2 +
      4 * (initialPotentialBound h params -
        lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
        params.beta := rfl

/-- The weight of accumulated squared gradient errors in the accumulated step-square bound. -/
@[expose] noncomputable def errorStepConstant (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) : ℝ :=
  gradientErrorStepWeight params.beta (lyapunovErrorConstant h params)

/-- The accumulated gradient-error weight is eight times the Lyapunov error coefficient
divided by the proximal parameter. -/
theorem errorStepConstant_def (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    errorStepConstant h params = 8 * lyapunovErrorConstant h params / params.beta := rfl

/-- If the initial point lies in the regularity region, the deterministic initial
potential is at least the uniform Lyapunov lower bound. -/
theorem initialPotentialGap_nonneg_of_mem_region
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) (hx₀ : x₀ ∈ h.region) :
    0 ≤ initialPotentialBound h params -
      lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho := by
  have hobjective : h.objectiveLower ≤ f x₀ := h.objectiveLower_le x₀ hx₀
  have hmultiplierConstant :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hgradientTerm :
      0 ≤ (h.gradientBound : ℝ) * params.delta := by positivity
  have hmultiplierTerm :
      0 ≤ 4 * (params.multiplierBound : ℝ) ^ 2 / params.rho := by positivity
  have hcorrectionTerm :
      0 ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * (params.delta : ℝ) ^ 2 :=
    mul_nonneg (div_nonneg hmultiplierConstant hrho.le) (sq_nonneg _)
  have hlowerCorrection :
      0 ≤ (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) := by positivity
  rw [initialPotentialBound_def, lyapunovLowerBoundValue_def]
  linarith

/-- The initial stochastic step allowance is strictly positive when the initial
point lies in the regularity region. -/
theorem initialStepBound_pos_of_mem_region
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) (hx₀ : x₀ ∈ h.region) :
    0 < initialStepBound h params := by
  have hgap := initialPotentialGap_nonneg_of_mem_region h params hx₀
  have hdelta : 0 < (params.delta : ℝ) := params.spec.1.1
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  rw [initialStepBound_def]
  positivity

/-- The base stochastic Lyapunov coefficient on consecutive squared gradient
errors is strictly positive. -/
theorem lyapunovErrorConstant_pos
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    0 < lyapunovErrorConstant h params := by
  -- The positive `2 / beta` branch dominates the remaining nonnegative term.
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hmultiplierError : 0 ≤ LALM.multiplierErrorConstant h := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  rw [lyapunovErrorConstant_def]
  positivity

end LALM.Base

namespace LALM.FiniteStopped.StoppedAttemptAnalysis

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)} {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/- From the stopped-schedule estimates by Zichen Wang, ReasBook. -/
/-- The base stochastic error-step coefficient is strictly positive for any valid parameters. -/
lemma errorStepConstant_pos
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀) :
    0 < LALM.Base.errorStepConstant h params := by
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hfirst : 0 < (2 : ℝ) / params.beta := by positivity
  have hsecond : 0 ≤ LALM.multiplierErrorConstant h / params.rho := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  have hlyapunov : 0 < LALM.Base.lyapunovErrorConstant h params := by
    rw [LALM.Base.lyapunovErrorConstant_def]
    exact add_pos_of_pos_of_nonneg hfirst hsecond
  rw [LALM.Base.errorStepConstant_def]
  positivity

end LALM.FiniteStopped.StoppedAttemptAnalysis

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
variable (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
  h oracle ℙ x₀ multiplier₀ params Q B b)

/-- Subtracting two stochastic perturbed-multiplier
identities exposes the multiplier increment and both gradient errors. -/
private lemma constraintGradientMultiplierIncrement
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (ω : Ω) :
    EqualityConstrained.constraintGradient c (run.point k ω)
        (run.multiplier (k + 1) ω - run.multiplier k ω) =
      (-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω)) +
        ((params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)) +
        (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω) +
        (run.gradientError (k - 1) ω - run.gradientError k ω) := by
  -- Normalize the predecessor successor and expand each estimator error once.
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hcurrent := perturbedMultiplierIdentity run k ω
  have hprevious := perturbedMultiplierIdentity run (k - 1) ω
  simp only [Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta]
    at hcurrent hprevious
  rw [hpred] at hprevious
  rw [run.gradientError_apply, run.gradientError_apply]
  simp only [map_sub, sub_apply]
  linear_combination (norm := module) hcurrent - hprevious

/-- On an admissible stochastic segment, a bounded step
controls the penalty-scaled constraint-gradient image of its Taylor error. -/
lemma norm_scaledConstraintGradientError_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (j : ℕ) (ω : Ω)
    (hsegment : segment ℝ (run.point j ω) (run.point (j + 1) ω) ⊆ h.region)
    (hstep : ‖run.step j ω‖ ≤ params.delta) :
    ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point j ω)
        (constraintLinearizationError run j ω)‖ ≤
      params.rho * h.constraintGradientBound * linearizationConstant h * params.delta *
        ‖run.step j ω‖ := by
  -- Pass from the operator norm to the quadratic Taylor bound, then linearize it.
  have hx : run.point j ω ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hoperator := h.norm_constraintGradient_le (run.point j ω) hx
  have herror := norm_constraintLinearizationError_le run j ω hsegment
  have happlication :
      ‖EqualityConstrained.constraintGradient c (run.point j ω)
          (constraintLinearizationError run j ω)‖ ≤
        h.constraintGradientBound * ‖constraintLinearizationError run j ω‖ :=
    (EqualityConstrained.constraintGradient c (run.point j ω)).le_opNorm
      (constraintLinearizationError run j ω) |>.trans
        (mul_le_mul_of_nonneg_right hoperator (norm_nonneg _))
  have hlinearized :
      ‖EqualityConstrained.constraintGradient c (run.point j ω)
          (constraintLinearizationError run j ω)‖ ≤
        h.constraintGradientBound *
          (linearizationConstant h * ‖run.step j ω‖ ^ 2) :=
    happlication.trans
      (mul_le_mul_of_nonneg_left herror (NNReal.coe_nonneg h.constraintGradientBound))
  have hstepProduct :
      ‖run.step j ω‖ * ‖run.step j ω‖ ≤ params.delta * ‖run.step j ω‖ :=
    mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  have hcoefficientNonneg :
      0 ≤ (params.rho : ℝ) * h.constraintGradientBound * linearizationConstant h := by
    positivity
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  calc
    params.rho * ‖EqualityConstrained.constraintGradient c (run.point j ω)
        (constraintLinearizationError run j ω)‖ ≤
        params.rho *
          (h.constraintGradientBound *
            (linearizationConstant h * ‖run.step j ω‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hlinearized hρ.le
    _ = (params.rho * h.constraintGradientBound * linearizationConstant h) *
        (‖run.step j ω‖ * ‖run.step j ω‖) := by ring
    _ ≤ (params.rho * h.constraintGradientBound * linearizationConstant h) *
        (params.delta * ‖run.step j ω‖) :=
      mul_le_mul_of_nonneg_left hstepProduct hcoefficientNonneg
    _ = params.rho * h.constraintGradientBound * linearizationConstant h * params.delta *
        ‖run.step j ω‖ := by ring

/-- The constraint-gradient image of a stochastic
multiplier increment is controlled by two steps and two gradient errors. -/
private lemma normConstraintGradientMultiplierIncrement_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) (ω : Ω) :
    ‖EqualityConstrained.constraintGradient c (run.point k ω)
        (run.multiplier (k + 1) ω - run.multiplier k ω)‖ ≤
      _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
        _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step (k - 1) ω‖ +
        ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖ := by
  -- Extract both admissible segments and the uniform pathwise bounds.
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hk_previous : k - 1 < N := by omega
  have hsegments := (run.isAdmissiblePrefix_iff N).1 h_admissible
  have hsegmentCurrent := hsegments k hk ω
  have hsegmentPrevious := hsegments (k - 1) hk_previous ω
  have hxCurrent : run.point k ω ∈ h.region :=
    hsegmentCurrent (left_mem_segment ℝ _ _)
  have hxPrevious : run.point (k - 1) ω ∈ h.region :=
    hsegmentPrevious (left_mem_segment ℝ _ _)
  have hbounds := admissiblePrefix_bounds run N h_admissible
  have hstepCurrent := hbounds.1 k hk ω
  have hstepPrevious := hbounds.1 (k - 1) hk_previous ω
  have hk_le : k ≤ N := by omega
  have hmultiplier := hbounds.2 k hk_le ω
  have herrorCurrent :=
    norm_scaledConstraintGradientError_le run k ω hsegmentCurrent hstepCurrent
  have herrorPrevious :=
    norm_scaledConstraintGradientError_le run (k - 1) ω hsegmentPrevious hstepPrevious
  -- The point update identifies every regularity distance with the relevant step norm.
  have hpointDistance :
      dist (run.point (k - 1) ω) (run.point k ω) = ‖run.step (k - 1) ω‖ := by
    calc
      dist (run.point (k - 1) ω) (run.point k ω) =
          dist (run.point (k - 1) ω) (run.point (k - 1 + 1) ω) := by rw [hpred]
      _ = ‖run.step (k - 1) ω‖ := by
        rw [run.point_succ, dist_eq_norm, norm_sub_rev, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)‖ ≤
        h.gradientLipschitz * ‖run.step (k - 1) ω‖ := by
    calc
      ‖gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)‖ =
          dist (gradient f (run.point (k - 1) ω))
            (gradient f (run.point k ω)) := (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz * dist (run.point (k - 1) ω) (run.point k ω) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k - 1) ω) hxPrevious (run.point k ω) hxCurrent
      _ = h.gradientLipschitz * ‖run.step (k - 1) ω‖ := by rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ ≤
        h.constraintGradientLipschitz * ‖run.step (k - 1) ω‖ := by
    calc
      ‖EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ =
          dist (EqualityConstrained.constraintGradient c (run.point (k - 1) ω))
            (EqualityConstrained.constraintGradient c (run.point k ω)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.constraintGradientLipschitz *
          dist (run.point (k - 1) ω) (run.point k ω) :=
        h.lipschitzOn_constraintGradient.dist_le_mul
          (run.point (k - 1) ω) hxPrevious (run.point k ω) hxCurrent
      _ = h.constraintGradientLipschitz * ‖run.step (k - 1) ω‖ := by
        rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step (k - 1) ω‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)‖ ≤
          ‖EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω)‖ *
              ‖run.multiplier k ω‖ :=
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)).le_opNorm
            (run.multiplier k ω)
      _ ≤ (h.constraintGradientLipschitz * ‖run.step (k - 1) ω‖) *
          params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step (k - 1) ω‖ := by ring
  have hβ : 0 < (params.beta : ℝ) := params.spec.1.2.1
  -- Combine each proximal/Taylor pair into the named primal coefficient.
  have hcurrentPair :
      ‖-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω)‖ ≤
        _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ := by
    calc
      ‖-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ := norm_add_le _ _
      _ = params.beta * ‖run.step k ω‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ]
      _ ≤ params.beta * ‖run.step k ω‖ +
          params.rho * h.constraintGradientBound * linearizationConstant h * params.delta *
            ‖run.step k ω‖ := add_le_add_right herrorCurrent _
      _ = _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ := by
        rw [_root_.LALM.primalConstant_def]
        ring
  have hpreviousPair :
      ‖(params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)‖ ≤
        _root_.LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step (k - 1) ω‖ := by
    calc
      ‖(params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)‖ ≤
          ‖(params.beta : ℝ) • run.step (k - 1) ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)‖ :=
        norm_sub_le _ _
      _ = params.beta * ‖run.step (k - 1) ω‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      _ ≤ params.beta * ‖run.step (k - 1) ω‖ +
          params.rho * h.constraintGradientBound * linearizationConstant h * params.delta *
            ‖run.step (k - 1) ω‖ := add_le_add_right herrorPrevious _
      _ = _root_.LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step (k - 1) ω‖ := by
        rw [_root_.LALM.primalConstant_def]
        ring
  have hdeterministicCore :
      ‖(-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω)) +
        ((params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)) +
        (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)‖ ≤
        _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
          _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖ := by
    calc
      ‖(-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
              (constraintLinearizationError run k ω)) +
          ((params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)) +
          (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
              (constraintLinearizationError run k ω)‖ +
          ‖(params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)‖ +
          ‖gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)‖ +
          ‖(EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω)‖ := by
        have hfirst := norm_add_le
          (-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω))
          ((params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω))
        have hsecond := norm_add_le
          ((-(params.beta : ℝ) • run.step k ω +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                (run.point k ω) (constraintLinearizationError run k ω)) +
            ((params.beta : ℝ) • run.step (k - 1) ω -
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)))
          (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω))
        have hthird := norm_add_le
          (((-(params.beta : ℝ) • run.step k ω +
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                  (run.point k ω) (constraintLinearizationError run k ω)) +
              ((params.beta : ℝ) • run.step (k - 1) ω -
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                  (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω))) +
            (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)))
          ((EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω))
        linarith
      _ ≤ _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
          _root_.LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step (k - 1) ω‖ +
          h.gradientLipschitz * ‖run.step (k - 1) ω‖ +
          h.constraintGradientLipschitz * params.multiplierBound *
            ‖run.step (k - 1) ω‖ :=
        add_le_add (add_le_add (add_le_add hcurrentPair hpreviousPair)
          hgradientDifference) hoperatorApplied
      _ = _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
          _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖ := by
        rw [_root_.LALM.primalComparisonConstant_def]
        ring
  -- Add the remaining estimator-error difference after the deterministic core.
  rw [constraintGradientMultiplierIncrement run k hk_pos ω]
  calc
    ‖((-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
            (constraintLinearizationError run k ω)) +
        ((params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)) +
        (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)) +
        (run.gradientError (k - 1) ω - run.gradientError k ω)‖ ≤
        ‖(-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k ω)
              (constraintLinearizationError run k ω)) +
          ((params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω) (constraintLinearizationError run (k - 1) ω)) +
          (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω)‖ +
        ‖run.gradientError (k - 1) ω - run.gradientError k ω‖ := norm_add_le _ _
    _ ≤ (_root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
          _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖) +
        (‖run.gradientError (k - 1) ω‖ + ‖run.gradientError k ω‖) :=
      add_le_add hdeterministicCore (norm_sub_le _ _)
    _ = _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
        _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step (k - 1) ω‖ +
        ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖ := by ring

/-- Stochastic model optimality gives the exact change
of the linearized augmented-Lagrangian terms. -/
private lemma linearizedAugmentedLagrangianChange_eq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    ⟪run.gradientEstimate k ω, run.step k ω⟫_ℝ +
          ⟪run.multiplier k ω,
            fderiv ℝ c (run.point k ω) (run.step k ω)⟫_ℝ +
        (params.rho / 2) *
          (‖c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)‖ ^ 2 -
            ‖c (run.point k ω)‖ ^ 2) =
      -params.beta * ‖run.step k ω‖ ^ 2 -
        (params.rho / 2) *
          ‖fderiv ℝ c (run.point k ω) (run.step k ω)‖ ^ 2 := by
  have hminimizes := run.minimizes_step k ω
  rw [← run.gradientEstimate_apply] at hminimizes
  have hfirstOrder := LALM.stepModelWithGradientOptimality c
    (run.gradientEstimate k ω) params.rho params.beta
    (run.point k ω) (run.multiplier k ω) (run.step k ω) hminimizes
  have hoptimal := congrArg (fun v ↦ ⟪v, run.step k ω⟫_ℝ) hfirstOrder
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    inner_zero_left] at hoptimal
  rw [norm_add_sq_real]
  nlinarith

/-- The true constraint value is its linearized value
plus the stochastic linearization error. -/
private lemma constraintValue_eq_linearization_add_error
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    c (run.point (k + 1) ω) =
      c (run.point k ω) + fderiv ℝ c (run.point k ω) (run.step k ω) +
        constraintLinearizationError run k ω := by
  rw [constraintLinearizationError_def]
  module

/-- One stochastic augmented-Lagrangian difference
splits into its linearized part and two Taylor remainders. -/
private lemma augmentedLagrangianChange_eq_linearized
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier k ω) -
        ℒ[f, c; params.rho](run.point k ω, run.multiplier k ω) =
      (f (run.point (k + 1) ω) - f (run.point k ω)) +
        ⟪run.multiplier k ω,
          fderiv ℝ c (run.point k ω) (run.step k ω)⟫_ℝ +
        (params.rho / 2) *
          (‖c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)‖ ^ 2 -
            ‖c (run.point k ω)‖ ^ 2) +
        ⟪run.multiplier k ω + (params.rho : ℝ) •
            (c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)),
          constraintLinearizationError run k ω⟫_ℝ +
        (params.rho / 2) * ‖constraintLinearizationError run k ω‖ ^ 2 := by
  rw [augmentedLagrangian_def, augmentedLagrangian_def,
    constraintValue_eq_linearization_add_error run k ω, norm_add_sq_real]
  simp only [inner_add_right, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial]
  ring

/-- The stochastic constraint linearization error
contributes at most the constraint part of the model constant. -/
private lemma constraintRemainderContribution_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hsegment : segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hstep : ‖run.step k ω‖ ≤ params.delta)
    (heffective :
      ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ ≤
        3 * (params.multiplierBound : ℝ)) :
    ⟪run.multiplier k ω + (params.rho : ℝ) •
          (c (run.point k ω) +
            fderiv ℝ c (run.point k ω) (run.step k ω)),
        constraintLinearizationError run k ω⟫_ℝ +
        (params.rho / 2) * ‖constraintLinearizationError run k ω‖ ^ 2 ≤
      (linearizationConstant h *
          (3 * params.multiplierBound +
            params.rho * h.constraintGradientBound * params.delta) +
        (params.rho / 2) * linearizationConstant h ^ 2 * params.delta ^ 2) *
          ‖run.step k ω‖ ^ 2 := by
  have hx : run.point k ω ∈ h.region :=
    hsegment (left_mem_segment ℝ _ _)
  have hderivativeNorm :
      ‖fderiv ℝ c (run.point k ω)‖ ≤ h.constraintGradientBound := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    exact h.norm_constraintGradient_le (run.point k ω) hx
  have hlinearizedStep :
      ‖fderiv ℝ c (run.point k ω) (run.step k ω)‖ ≤
        h.constraintGradientBound * ‖run.step k ω‖ := by
    calc
      ‖fderiv ℝ c (run.point k ω) (run.step k ω)‖ ≤
          ‖fderiv ℝ c (run.point k ω)‖ * ‖run.step k ω‖ :=
        (fderiv ℝ c (run.point k ω)).le_opNorm (run.step k ω)
      _ ≤ h.constraintGradientBound * ‖run.step k ω‖ :=
        mul_le_mul_of_nonneg_right hderivativeNorm (norm_nonneg _)
  have heffectiveLinearized :
      ‖run.multiplier k ω + (params.rho : ℝ) •
          (c (run.point k ω) +
            fderiv ℝ c (run.point k ω) (run.step k ω))‖ ≤
        3 * params.multiplierBound +
          params.rho * h.constraintGradientBound * params.delta := by
    have hdecomposition :
        run.multiplier k ω + (params.rho : ℝ) •
            (c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)) =
          (run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)) +
            (params.rho : ℝ) •
              fderiv ℝ c (run.point k ω) (run.step k ω) := by
      module
    rw [hdecomposition]
    have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
    calc
      ‖(run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)) +
          (params.rho : ℝ) •
            fderiv ℝ c (run.point k ω) (run.step k ω)‖ ≤
          ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ +
            ‖(params.rho : ℝ) •
              fderiv ℝ c (run.point k ω) (run.step k ω)‖ := norm_add_le _ _
      _ ≤ 3 * params.multiplierBound +
          params.rho * (h.constraintGradientBound * ‖run.step k ω‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
        exact add_le_add heffective
          (mul_le_mul_of_nonneg_left hlinearizedStep hρ.le)
      _ ≤ 3 * params.multiplierBound +
          params.rho * h.constraintGradientBound * params.delta := by
        have hcoefficient :
            (0 : ℝ) ≤ params.rho * h.constraintGradientBound := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hstep hcoefficient]
  have herror := norm_constraintLinearizationError_le run k ω hsegment
  have hlinearizedBoundNonneg :
      (0 : ℝ) ≤ 3 * params.multiplierBound +
        params.rho * h.constraintGradientBound * params.delta :=
    (norm_nonneg _).trans heffectiveLinearized
  have hinnerContribution :
      ⟪run.multiplier k ω + (params.rho : ℝ) •
            (c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)),
          constraintLinearizationError run k ω⟫_ℝ ≤
        linearizationConstant h *
          (3 * params.multiplierBound +
            params.rho * h.constraintGradientBound * params.delta) *
              ‖run.step k ω‖ ^ 2 := by
    calc
      ⟪run.multiplier k ω + (params.rho : ℝ) •
            (c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)),
          constraintLinearizationError run k ω⟫_ℝ ≤
          ‖run.multiplier k ω + (params.rho : ℝ) •
            (c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω))‖ *
              ‖constraintLinearizationError run k ω‖ := real_inner_le_norm _ _
      _ ≤ (3 * params.multiplierBound +
            params.rho * h.constraintGradientBound * params.delta) *
          (linearizationConstant h * ‖run.step k ω‖ ^ 2) :=
        mul_le_mul heffectiveLinearized herror (norm_nonneg _) hlinearizedBoundNonneg
      _ = linearizationConstant h *
          (3 * params.multiplierBound +
            params.rho * h.constraintGradientBound * params.delta) *
              ‖run.step k ω‖ ^ 2 := by ring
  have hdeltaNonneg : (0 : ℝ) ≤ params.delta := by positivity
  have hstepSq :
      ‖run.step k ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hdeltaNonneg).2 hstep
  have herrorSq :
      ‖constraintLinearizationError run k ω‖ ^ 2 ≤
        linearizationConstant h ^ 2 * params.delta ^ 2 *
          ‖run.step k ω‖ ^ 2 := by
    have herrorBoundNonneg :
        (0 : ℝ) ≤ linearizationConstant h * ‖run.step k ω‖ ^ 2 := by
      positivity
    have hsquaredError :
        ‖constraintLinearizationError run k ω‖ ^ 2 ≤
          (linearizationConstant h * ‖run.step k ω‖ ^ 2) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) herrorBoundNonneg).2 herror
    calc
      ‖constraintLinearizationError run k ω‖ ^ 2 ≤
          (linearizationConstant h * ‖run.step k ω‖ ^ 2) ^ 2 := hsquaredError
      _ = linearizationConstant h ^ 2 *
          ‖run.step k ω‖ ^ 2 * ‖run.step k ω‖ ^ 2 := by ring
      _ ≤ linearizationConstant h ^ 2 *
          (params.delta : ℝ) ^ 2 * ‖run.step k ω‖ ^ 2 := by
        gcongr
      _ = linearizationConstant h ^ 2 * params.delta ^ 2 *
          ‖run.step k ω‖ ^ 2 := by ring
  have hpenaltyContribution :
      (params.rho / 2) * ‖constraintLinearizationError run k ω‖ ^ 2 ≤
        (params.rho / 2) * linearizationConstant h ^ 2 * params.delta ^ 2 *
          ‖run.step k ω‖ ^ 2 := by
    have hrhoHalf : (0 : ℝ) ≤ (params.rho : ℝ) / 2 := by positivity
    calc
      (params.rho / 2) * ‖constraintLinearizationError run k ω‖ ^ 2 ≤
          (params.rho / 2) *
            (linearizationConstant h ^ 2 * params.delta ^ 2 *
              ‖run.step k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left herrorSq hrhoHalf
      _ = (params.rho / 2) * linearizationConstant h ^ 2 * params.delta ^ 2 *
          ‖run.step k ω‖ ^ 2 := by ring
  nlinarith

/-- The stochastic augmented-Lagrangian change is
bounded by its linearized change plus the model remainder. -/
private lemma augmentedLagrangianChange_le_modelConstant
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hsegment : segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hstep : ‖run.step k ω‖ ≤ params.delta)
    (heffective :
      ‖run.multiplier k ω + (params.rho : ℝ) • c (run.point k ω)‖ ≤
        3 * (params.multiplierBound : ℝ)) :
    ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier k ω) -
        ℒ[f, c; params.rho](run.point k ω, run.multiplier k ω) ≤
      (⟪gradient f (run.point k ω), run.step k ω⟫_ℝ +
          ⟪run.multiplier k ω,
            fderiv ℝ c (run.point k ω) (run.step k ω)⟫_ℝ +
        (params.rho / 2) *
          (‖c (run.point k ω) +
              fderiv ℝ c (run.point k ω) (run.step k ω)‖ ^ 2 -
            ‖c (run.point k ω)‖ ^ 2)) +
        _root_.LALM.modelConstant h params.delta params.rho params.multiplierBound *
          ‖run.step k ω‖ ^ 2 := by
  have hobjective :
      f (run.point (k + 1) ω) - f (run.point k ω) ≤
        ⟪gradient f (run.point k ω), run.step k ω⟫_ℝ +
          (h.gradientLipschitz : ℝ) / 2 * ‖run.step k ω‖ ^ 2 := by
    have htaylor := h.objectiveChange_le (run.point k ω) (run.point (k + 1) ω) hsegment
    rw [run.point_succ, add_sub_cancel_left] at htaylor
    rw [run.point_succ]
    exact htaylor
  have hconstraint :=
    constraintRemainderContribution_le run k ω hsegment hstep heffective
  rw [augmentedLagrangianChange_eq_linearized run k ω, _root_.LALM.modelConstant_def]
  nlinarith

/-- On an admissible stochastic prefix, one step decreases the
augmented Lagrangian up to the current projected-gradient error. -/
theorem baseAugmentedLagrangianDescent
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N) (hk : k < N)
    (ω : Ω) :
    ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier k ω) ≤
      ℒ[f, c; params.rho](run.point k ω, run.multiplier k ω) -
        (params.beta / 2) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
  have hsegment := (run.isAdmissiblePrefix_iff N).1 h_admissible k hk ω
  have hnormBounds := admissiblePrefix_bounds run N h_admissible
  have hstep := hnormBounds.1 k hk ω
  have hMultiplier :
      ∀ j ≤ k, ‖run.multiplier j ω‖ ≤ params.multiplierBound := by
    intro j hj
    exact hnormBounds.2 j (le_trans hj (Nat.le_of_lt hk)) ω
  have heffective := norm_effectiveMultiplier_le run k ω hMultiplier
  have hchange := augmentedLagrangianChange_le_modelConstant
    run k ω hsegment hstep heffective
  have hlinearized := linearizedAugmentedLagrangianChange_eq run k ω
  have hgradientIdentity :
      gradient f (run.point k ω) =
        run.gradientEstimate k ω - run.gradientError k ω := by
    rw [run.gradientError_apply]
    module
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hquarterBeta : 0 < (params.beta : ℝ) / 4 := by positivity
  have hinverseQuarterBeta :
      ((params.beta : ℝ) / 4)⁻¹ = 4 / params.beta := by
    field_simp [hbeta.ne']
  have htwoProduct := two_mul_le_add_mul_sq
    (a := ‖run.step k ω‖) (b := ‖run.gradientError k ω‖) hquarterBeta
  rw [hinverseQuarterBeta] at htwoProduct
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hyoung :
      ‖run.step k ω‖ * ‖run.gradientError k ω‖ ≤
        (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
    calc
      ‖run.step k ω‖ * ‖run.gradientError k ω‖ =
          (2 * ‖run.step k ω‖ * ‖run.gradientError k ω‖) / 2 := by ring
      _ ≤ ((params.beta / 4) * ‖run.step k ω‖ ^ 2 +
          (4 / params.beta) * ‖run.gradientError k ω‖ ^ 2) / 2 :=
        div_le_div_of_nonneg_right htwoProduct htwoNonneg
      _ = (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by ring
  have hinnerNorm := real_inner_le_norm
    (-run.gradientError k ω) (run.step k ω)
  simp only [inner_neg_left, norm_neg] at hinnerNorm
  have hyoungCommuted :
      ‖run.gradientError k ω‖ * ‖run.step k ω‖ ≤
        (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
    simpa only [mul_comm] using hyoung
  have hinner :
      -⟪run.gradientError k ω, run.step k ω⟫_ℝ ≤
        (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
    exact hinnerNorm.trans hyoungCommuted
  have hmodelTerm :
      _root_.LALM.modelConstant h params.delta params.rho params.multiplierBound *
          ‖run.step k ω‖ ^ 2 ≤
        (3 * (params.beta : ℝ) / 8) * ‖run.step k ω‖ ^ 2 :=
    mul_le_mul_of_nonneg_right params.modelConstant_le (sq_nonneg _)
  have hpenaltyNonneg :
      (0 : ℝ) ≤ (params.rho / 2) *
        ‖fderiv ℝ c (run.point k ω) (run.step k ω)‖ ^ 2 := by
    positivity
  rw [hgradientIdentity, inner_sub_left] at hchange
  have hchangeFinal :
      ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier k ω) -
          ℒ[f, c; params.rho](run.point k ω, run.multiplier k ω) ≤
        -(params.beta / 2) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
    nlinarith
  linarith

/-- The squared stochastic multiplier increment is
controlled by two step squares and two gradient-error squares. -/
theorem norm_multiplier_increment_sq_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) (ω : Ω) :
    ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 ≤
      _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
      multiplierErrorConstant h *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- LICQ lifts the comparison estimate from the constraint-gradient image.
  have hsegments := (run.isAdmissiblePrefix_iff N).1 h_admissible
  have hsegment := hsegments k hk ω
  have hx : run.point k ω ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hcomparison :=
    normConstraintGradientMultiplierIncrement_le run h_admissible hk_pos hk ω
  have hlicq := h.licqLowerBound (run.point k ω) hx
    (run.multiplier (k + 1) ω - run.multiplier k ω)
  have hscaled := hlicq.trans hcomparison
  have hprimalNonneg :
      0 ≤ _root_.LALM.primalConstant h params.delta params.beta params.rho := by
    rw [_root_.LALM.primalConstant_def]
    positivity
  have hcomparisonNonneg :
      0 ≤ _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [_root_.LALM.primalComparisonConstant_def]
    positivity
  have hrightNonneg :
      0 ≤ _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
        _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step (k - 1) ω‖ +
        ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖ := by
    positivity
  have hleftNonneg :
      0 ≤ (h.licqModulus : ℝ) *
        ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ := by positivity
  have hscaledSquare :
      ((h.licqModulus : ℝ) *
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖) ^ 2 ≤
        (_root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖ +
          _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖ +
          ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖) ^ 2 :=
    (sq_le_sq₀ hleftNonneg hrightNonneg).2 hscaled
  -- Apply the four-term square inequality and dominate both primal coefficients by a maximum.
  let a := _root_.LALM.primalConstant h params.delta params.beta params.rho * ‖run.step k ω‖
  let b := _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
    params.multiplierBound * ‖run.step (k - 1) ω‖
  let e₀ := ‖run.gradientError k ω‖
  let e₁ := ‖run.gradientError (k - 1) ω‖
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have he : (e₀ + e₁) ^ 2 ≤ 2 * (e₀ ^ 2 + e₁ ^ 2) := by
    nlinarith [sq_nonneg (e₀ - e₁)]
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hfourNonneg : (0 : ℝ) ≤ 4 := by norm_num
  have hfour :
      (a + b + e₀ + e₁) ^ 2 ≤
        4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by
    calc
      (a + b + e₀ + e₁) ^ 2 = ((a + b) + (e₀ + e₁)) ^ 2 := by ring
      _ ≤ 2 * ((a + b) ^ 2 + (e₀ + e₁) ^ 2) := by
        nlinarith [sq_nonneg ((a + b) - (e₀ + e₁))]
      _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * (e₀ ^ 2 + e₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hab he) htwo
      _ = 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by ring
  have hprimalMax :
      _root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2 ≤
        max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) := le_max_left _ _
  have hcomparisonMax :
      _root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 ≤
        max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) := le_max_right _ _
  have haSquare :
      a ^ 2 ≤
        max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) * ‖run.step k ω‖ ^ 2 := by
    dsimp only [a]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hprimalMax (sq_nonneg _)
  have hbSquare :
      b ^ 2 ≤
        max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) * ‖run.step (k - 1) ω‖ ^ 2 := by
    dsimp only [b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hcomparisonMax (sq_nonneg _)
  have hsquares :
      a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2 ≤
        max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
            (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    dsimp only [e₀, e₁]
    calc
      a ^ 2 + b ^ 2 + ‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2 ≤
          (max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) * ‖run.step k ω‖ ^ 2 +
            max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) * ‖run.step (k - 1) ω‖ ^ 2) +
            ‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2 := by
        exact add_le_add
          (add_le_add (add_le_add haSquare hbSquare) (le_refl _)) (le_refl _)
      _ = max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
            (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  have hscaledExpanded :
      (h.licqModulus : ℝ) ^ 2 *
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 ≤
        4 *
          (max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    calc
      (h.licqModulus : ℝ) ^ 2 *
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 =
          ((h.licqModulus : ℝ) *
            ‖run.multiplier (k + 1) ω - run.multiplier k ω‖) ^ 2 := by ring
      _ ≤ (a + b + e₀ + e₁) ^ 2 := by
        simpa only [a, b, e₀, e₁] using hscaledSquare
      _ ≤ 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := hfour
      _ ≤ 4 *
          (max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsquares hfourNonneg
  -- Divide by the positive LICQ modulus and unfold the two named coefficients.
  have hσsq : 0 < (h.licqModulus : ℝ) ^ 2 := sq_pos_of_pos h.licqModulus_pos
  have hscaledCommuted :
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 *
          (h.licqModulus : ℝ) ^ 2 ≤
        4 *
          (max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    simpa only [mul_comm] using hscaledExpanded
  calc
    ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 ≤
        (4 *
          (max (_root_.LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (_root_.LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2))) /
          (h.licqModulus : ℝ) ^ 2 :=
      (le_div_iff₀ hσsq).2 hscaledCommuted
    _ = _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
      multiplierErrorConstant h *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
      rw [_root_.LALM.multiplierPrimalConstant_def, multiplierErrorConstant_def]
      ring

/-- A multiplier update increases the augmented
Lagrangian by the squared multiplier increment divided by the penalty. -/
private lemma augmentedLagrangianMultiplierSucc_eq
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier (k + 1) ω) =
      ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier k ω) +
        ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 / params.rho := by
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hupdate :
      run.multiplier (k + 1) ω = run.multiplier k ω +
        (params.rho : ℝ) • c (run.point (k + 1) ω) :=
    run.multiplier_succ k ω
  rw [augmentedLagrangian_def, augmentedLagrangian_def, hupdate,
    inner_add_left, inner_smul_left, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hρ, real_inner_self_eq_norm_sq,
    starRingEnd_apply, star_trivial]
  field_simp [hρ.ne']
  ring

/-- Explicit segment, step, and multiplier bounds
control the constraint-gradient image of one multiplier increment. -/
private lemma normPathConstraintGradientMultiplierIncrement_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (ω : Ω)
    (hsegmentCurrent :
      segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hsegmentPrevious :
      segment ℝ (run.point (k - 1) ω) (run.point k ω) ⊆ h.region)
    (hstepCurrent : ‖run.step k ω‖ ≤ params.delta)
    (hstepPrevious : ‖run.step (k - 1) ω‖ ≤ params.delta)
    (hmultiplier : ‖run.multiplier k ω‖ ≤ params.multiplierBound) :
    ‖EqualityConstrained.constraintGradient c (run.point k ω)
        (run.multiplier (k + 1) ω - run.multiplier k ω)‖ ≤
      LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ +
        LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step (k - 1) ω‖ +
        ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖ := by
  -- Record the two regular endpoints and their Taylor remainder bounds.
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hxCurrent : run.point k ω ∈ h.region :=
    hsegmentCurrent (left_mem_segment ℝ _ _)
  have hxPrevious : run.point (k - 1) ω ∈ h.region :=
    hsegmentPrevious (left_mem_segment ℝ _ _)
  have hsegmentPrevious' :
      segment ℝ (run.point (k - 1) ω) (run.point (k - 1 + 1) ω) ⊆
        h.region := by
    simpa only [hpred] using hsegmentPrevious
  have herrorCurrent := norm_scaledConstraintGradientError_le run k ω
    hsegmentCurrent hstepCurrent
  have herrorPrevious := norm_scaledConstraintGradientError_le run (k - 1) ω
    hsegmentPrevious' hstepPrevious
  have hpointDistance :
      dist (run.point (k - 1) ω) (run.point k ω) =
        ‖run.step (k - 1) ω‖ := by
    calc
      dist (run.point (k - 1) ω) (run.point k ω) =
          dist (run.point (k - 1) ω) (run.point (k - 1 + 1) ω) := by
        rw [hpred]
      _ = ‖run.step (k - 1) ω‖ := by
        rw [run.point_succ, dist_eq_norm, norm_sub_rev, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)‖ ≤
        h.gradientLipschitz * ‖run.step (k - 1) ω‖ := by
    calc
      ‖gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)‖ =
          dist (gradient f (run.point (k - 1) ω))
            (gradient f (run.point k ω)) := (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz *
          dist (run.point (k - 1) ω) (run.point k ω) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k - 1) ω) hxPrevious (run.point k ω) hxCurrent
      _ = h.gradientLipschitz * ‖run.step (k - 1) ω‖ := by
        rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ ≤
        h.constraintGradientLipschitz * ‖run.step (k - 1) ω‖ := by
    calc
      ‖EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ =
          dist (EqualityConstrained.constraintGradient c (run.point (k - 1) ω))
            (EqualityConstrained.constraintGradient c (run.point k ω)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.constraintGradientLipschitz *
          dist (run.point (k - 1) ω) (run.point k ω) :=
        h.lipschitzOn_constraintGradient.dist_le_mul
          (run.point (k - 1) ω) hxPrevious (run.point k ω) hxCurrent
      _ = h.constraintGradientLipschitz * ‖run.step (k - 1) ω‖ := by
        rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step (k - 1) ω‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)‖ ≤
          ‖EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω)‖ *
              ‖run.multiplier k ω‖ :=
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)).le_opNorm
            (run.multiplier k ω)
      _ ≤ (h.constraintGradientLipschitz * ‖run.step (k - 1) ω‖) *
          params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step (k - 1) ω‖ := by ring
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  -- Combine each proximal/Taylor pair into the canonical primal coefficient.
  have hcurrentPair :
      ‖-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ ≤
        LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ := by
    calc
      ‖-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ :=
        norm_add_le _ _
      _ = params.beta * ‖run.step k ω‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hbeta]
      _ ≤ params.beta * ‖run.step k ω‖ +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            params.delta * ‖run.step k ω‖ :=
        add_le_add_right herrorCurrent _
      _ = LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ := by
        rw [LALM.primalConstant_def]
        ring
  have hpreviousPair :
      ‖(params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω)
            (constraintLinearizationError run (k - 1) ω)‖ ≤
        LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step (k - 1) ω‖ := by
    calc
      ‖(params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω)
            (constraintLinearizationError run (k - 1) ω)‖ ≤
          ‖(params.beta : ℝ) • run.step (k - 1) ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω)
              (constraintLinearizationError run (k - 1) ω)‖ :=
        norm_sub_le _ _
      _ = params.beta * ‖run.step (k - 1) ω‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω)
            (constraintLinearizationError run (k - 1) ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbeta]
      _ ≤ params.beta * ‖run.step (k - 1) ω‖ +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            params.delta * ‖run.step (k - 1) ω‖ :=
        add_le_add_right herrorPrevious _
      _ = LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step (k - 1) ω‖ := by
        rw [LALM.primalConstant_def]
        ring
  have hdeterministicCore :
      ‖(-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        ((params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω)
            (constraintLinearizationError run (k - 1) ω)) +
        (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)‖ ≤
        LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step k ω‖ +
          LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖ := by
    calc
      ‖(-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)) +
          ((params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω)
              (constraintLinearizationError run (k - 1) ω)) +
          (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ +
          ‖(params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω)
              (constraintLinearizationError run (k - 1) ω)‖ +
          ‖gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)‖ +
          ‖(EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω)‖ := by
        have hfirst := norm_add_le
          (-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω))
          ((params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω)
              (constraintLinearizationError run (k - 1) ω))
        have hsecond := norm_add_le
          ((-(params.beta : ℝ) • run.step k ω +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                (run.point k ω) (constraintLinearizationError run k ω)) +
            ((params.beta : ℝ) • run.step (k - 1) ω -
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                (run.point (k - 1) ω)
                (constraintLinearizationError run (k - 1) ω)))
          (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω))
        have hthird := norm_add_le
          (((-(params.beta : ℝ) • run.step k ω +
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                  (run.point k ω) (constraintLinearizationError run k ω)) +
              ((params.beta : ℝ) • run.step (k - 1) ω -
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                  (run.point (k - 1) ω)
                  (constraintLinearizationError run (k - 1) ω))) +
            (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)))
          ((EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω))
        linarith
      _ ≤ LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step k ω‖ +
          LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step (k - 1) ω‖ +
          h.gradientLipschitz * ‖run.step (k - 1) ω‖ +
          h.constraintGradientLipschitz * params.multiplierBound *
            ‖run.step (k - 1) ω‖ :=
        add_le_add (add_le_add (add_le_add hcurrentPair hpreviousPair)
          hgradientDifference) hoperatorApplied
      _ = LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step k ω‖ +
          LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖ := by
        rw [LALM.primalComparisonConstant_def]
        ring
  -- Add the estimator-error difference after controlling the deterministic core.
  rw [constraintGradientMultiplierIncrement run k hk_pos ω]
  calc
    ‖((-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        ((params.beta : ℝ) • run.step (k - 1) ω -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) ω)
            (constraintLinearizationError run (k - 1) ω)) +
        (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier k ω)) +
        (run.gradientError (k - 1) ω - run.gradientError k ω)‖ ≤
        ‖(-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)) +
          ((params.beta : ℝ) • run.step (k - 1) ω -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point (k - 1) ω)
              (constraintLinearizationError run (k - 1) ω)) +
          (gradient f (run.point (k - 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k - 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier k ω)‖ +
        ‖run.gradientError (k - 1) ω - run.gradientError k ω‖ :=
      norm_add_le _ _
    _ ≤ (LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step k ω‖ +
          LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖) +
        (‖run.gradientError (k - 1) ω‖ + ‖run.gradientError k ω‖) :=
      add_le_add hdeterministicCore (norm_sub_le _ _)
    _ = LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ +
        LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step (k - 1) ω‖ +
        ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖ := by ring

/-- Fixed-path segment, step, and multiplier bounds
control the squared multiplier increment. -/
theorem norm_multiplier_increment_sq_le_of_pathBounds
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (ω : Ω)
    (hsegmentCurrent :
      segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hsegmentPrevious :
      segment ℝ (run.point (k - 1) ω) (run.point k ω) ⊆ h.region)
    (hstepCurrent : ‖run.step k ω‖ ≤ params.delta)
    (hstepPrevious : ‖run.step (k - 1) ω‖ ≤ params.delta)
    (hmultiplier : ‖run.multiplier k ω‖ ≤ params.multiplierBound) :
    ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 ≤
      LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- LICQ transfers the preceding constraint-gradient estimate to the
  -- multiplier increment itself.
  have hx : run.point k ω ∈ h.region :=
    hsegmentCurrent (left_mem_segment ℝ _ _)
  have hcomparison := normPathConstraintGradientMultiplierIncrement_le run k
    hk_pos ω hsegmentCurrent hsegmentPrevious hstepCurrent hstepPrevious
    hmultiplier
  have hlicq := h.licqLowerBound (run.point k ω) hx
    (run.multiplier (k + 1) ω - run.multiplier k ω)
  have hscaled := hlicq.trans hcomparison
  have hprimalNonneg :
      0 ≤ LALM.primalConstant h params.delta params.beta params.rho := by
    rw [LALM.primalConstant_def]
    positivity
  have hcomparisonNonneg :
      0 ≤ LALM.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.primalComparisonConstant_def]
    positivity
  have hrightNonneg :
      0 ≤ LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ +
        LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step (k - 1) ω‖ +
        ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖ := by
    positivity
  have hleftNonneg :
      0 ≤ (h.licqModulus : ℝ) *
        ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ := by
    positivity
  have hscaledSquare :
      ((h.licqModulus : ℝ) *
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖) ^ 2 ≤
        (LALM.primalConstant h params.delta params.beta params.rho *
            ‖run.step k ω‖ +
          LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step (k - 1) ω‖ +
          ‖run.gradientError k ω‖ + ‖run.gradientError (k - 1) ω‖) ^ 2 :=
    (sq_le_sq₀ hleftNonneg hrightNonneg).2 hscaled
  -- A four-term square estimate separates step and estimator contributions.
  let a := LALM.primalConstant h params.delta params.beta params.rho *
    ‖run.step k ω‖
  let d := LALM.primalComparisonConstant h params.delta params.beta params.rho
    params.multiplierBound * ‖run.step (k - 1) ω‖
  let e₀ := ‖run.gradientError k ω‖
  let e₁ := ‖run.gradientError (k - 1) ω‖
  have had : (a + d) ^ 2 ≤ 2 * (a ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - d)]
  have he : (e₀ + e₁) ^ 2 ≤ 2 * (e₀ ^ 2 + e₁ ^ 2) := by
    nlinarith [sq_nonneg (e₀ - e₁)]
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hfourNonneg : (0 : ℝ) ≤ 4 := by norm_num
  have hfour :
      (a + d + e₀ + e₁) ^ 2 ≤
        4 * (a ^ 2 + d ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by
    calc
      (a + d + e₀ + e₁) ^ 2 = ((a + d) + (e₀ + e₁)) ^ 2 := by ring
      _ ≤ 2 * ((a + d) ^ 2 + (e₀ + e₁) ^ 2) := by
        nlinarith [sq_nonneg ((a + d) - (e₀ + e₁))]
      _ ≤ 2 * (2 * (a ^ 2 + d ^ 2) + 2 * (e₀ ^ 2 + e₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add had he) htwo
      _ = 4 * (a ^ 2 + d ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by ring
  have hprimalMax :
      LALM.primalConstant h params.delta params.beta params.rho ^ 2 ≤
        max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) := le_max_left _ _
  have hcomparisonMax :
      LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 ≤
        max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) := le_max_right _ _
  have haSquare :
      a ^ 2 ≤
        max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) * ‖run.step k ω‖ ^ 2 := by
    dsimp only [a]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hprimalMax (sq_nonneg _)
  have hdSquare :
      d ^ 2 ≤
        max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2) * ‖run.step (k - 1) ω‖ ^ 2 := by
    dsimp only [d]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hcomparisonMax (sq_nonneg _)
  have hsquares :
      a ^ 2 + d ^ 2 + e₀ ^ 2 + e₁ ^ 2 ≤
        max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
            (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    dsimp only [e₀, e₁]
    calc
      a ^ 2 + d ^ 2 + ‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2 ≤
          (max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) * ‖run.step k ω‖ ^ 2 +
            max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) * ‖run.step (k - 1) ω‖ ^ 2) +
            ‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2 := by
        exact add_le_add
          (add_le_add (add_le_add haSquare hdSquare) (le_refl _)) (le_refl _)
      _ = max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
            (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  have hscaledExpanded :
      (h.licqModulus : ℝ) ^ 2 *
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 ≤
        4 *
          (max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    calc
      (h.licqModulus : ℝ) ^ 2 *
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 =
          ((h.licqModulus : ℝ) *
            ‖run.multiplier (k + 1) ω - run.multiplier k ω‖) ^ 2 := by ring
      _ ≤ (a + d + e₀ + e₁) ^ 2 := by
        simpa only [a, d, e₀, e₁] using hscaledSquare
      _ ≤ 4 * (a ^ 2 + d ^ 2 + e₀ ^ 2 + e₁ ^ 2) := hfour
      _ ≤ 4 *
          (max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsquares hfourNonneg
  -- Divide by the positive LICQ modulus and identify the named constants.
  have hsigmaSq : 0 < (h.licqModulus : ℝ) ^ 2 :=
    sq_pos_of_pos h.licqModulus_pos
  have hscaledCommuted :
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 *
          (h.licqModulus : ℝ) ^ 2 ≤
        4 *
          (max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    simpa only [mul_comm] using hscaledExpanded
  calc
    ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 ≤
        (4 *
          (max (LALM.primalConstant h params.delta params.beta params.rho ^ 2)
              (LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2))) /
          (h.licqModulus : ℝ) ^ 2 :=
      (le_div_iff₀ hsigmaSq).2 hscaledCommuted
    _ = LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
      rw [LALM.multiplierPrimalConstant_def, LALM.multiplierErrorConstant_def]
      ring

/-- Explicit pathwise segment, step, and multiplier
bounds give one-step augmented-Lagrangian descent. -/
private lemma pathAugmentedLagrangianDescent
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hsegment : segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hstep : ‖run.step k ω‖ ≤ params.delta)
    (hmultiplier : ∀ j ≤ k, ‖run.multiplier j ω‖ ≤ params.multiplierBound) :
    ℒ[f, c; params.rho](run.point (k + 1) ω, run.multiplier k ω) ≤
      ℒ[f, c; params.rho](run.point k ω, run.multiplier k ω) -
        (params.beta / 2) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
  -- The deterministic model decrease absorbs the pathwise Taylor remainder.
  have heffective := norm_effectiveMultiplier_le run k ω hmultiplier
  have hchange := augmentedLagrangianChange_le_modelConstant run k ω
    hsegment hstep heffective
  have hlinearized := linearizedAugmentedLagrangianChange_eq run k ω
  have hgradientIdentity :
      gradient f (run.point k ω) =
        run.gradientEstimate k ω - run.gradientError k ω := by
    rw [run.gradientError_apply]
    module
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hquarterBeta : 0 < (params.beta : ℝ) / 4 := by positivity
  have hinverseQuarterBeta :
      ((params.beta : ℝ) / 4)⁻¹ = 4 / params.beta := by
    field_simp [hbeta.ne']
  have htwoProduct := two_mul_le_add_mul_sq
    (a := ‖run.step k ω‖) (b := ‖run.gradientError k ω‖) hquarterBeta
  rw [hinverseQuarterBeta] at htwoProduct
  have hyoung :
      ‖run.step k ω‖ * ‖run.gradientError k ω‖ ≤
        (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
    have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ‖run.step k ω‖ * ‖run.gradientError k ω‖ =
          (2 * ‖run.step k ω‖ * ‖run.gradientError k ω‖) / 2 := by ring
      _ ≤ ((params.beta / 4) * ‖run.step k ω‖ ^ 2 +
          (4 / params.beta) * ‖run.gradientError k ω‖ ^ 2) / 2 :=
        div_le_div_of_nonneg_right htwoProduct htwoNonneg
      _ = (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by ring
  have hinnerNorm := real_inner_le_norm
    (-run.gradientError k ω) (run.step k ω)
  simp only [inner_neg_left, norm_neg] at hinnerNorm
  have hyoungCommuted :
      ‖run.gradientError k ω‖ * ‖run.step k ω‖ ≤
        (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 := by
    simpa only [mul_comm] using hyoung
  have hinner :
      -⟪run.gradientError k ω, run.step k ω⟫_ℝ ≤
        (params.beta / 8) * ‖run.step k ω‖ ^ 2 +
          (2 / params.beta) * ‖run.gradientError k ω‖ ^ 2 :=
    hinnerNorm.trans hyoungCommuted
  have hmodelTerm :
      LALM.modelConstant h params.delta params.rho params.multiplierBound *
          ‖run.step k ω‖ ^ 2 ≤
        (3 * (params.beta : ℝ) / 8) * ‖run.step k ω‖ ^ 2 :=
    mul_le_mul_of_nonneg_right params.modelConstant_le (sq_nonneg _)
  have hpenaltyNonneg :
      (0 : ℝ) ≤ (params.rho / 2) *
        ‖fderiv ℝ c (run.point k ω) (run.step k ω)‖ ^ 2 := by
    positivity
  rw [hgradientIdentity, inner_sub_left] at hchange
  nlinarith

/-- Explicit fixed-path bounds imply the stochastic
Lyapunov descent inequality at a positive iteration. -/
theorem lyapunov_descent_of_pathBounds
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (ω : Ω)
    (hsegmentCurrent :
      segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hsegmentPrevious :
      segment ℝ (run.point (k - 1) ω) (run.point k ω) ⊆ h.region)
    (hstepCurrent : ‖run.step k ω‖ ≤ params.delta)
    (hstepPrevious : ‖run.step (k - 1) ω‖ ≤ params.delta)
    (hmultipliers : ∀ j ≤ k + 1,
      ‖run.multiplier j ω‖ ≤ params.multiplierBound) :
    run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω ≤
      run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - (params.beta / 4) * ‖run.step k ω‖ ^ 2 +
        Base.lyapunovErrorConstant h params *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- Combine augmented-Lagrangian descent with the multiplier increment bound.
  have hmultiplierPrefix : ∀ j ≤ k,
      ‖run.multiplier j ω‖ ≤ params.multiplierBound := by
    intro j hj
    exact hmultipliers j (by omega)
  have hlagrangian := pathAugmentedLagrangianDescent run k ω
    hsegmentCurrent hstepCurrent hmultiplierPrefix
  have hmultiplier := norm_multiplier_increment_sq_le_of_pathBounds run k hk_pos ω
    hsegmentCurrent hsegmentPrevious hstepCurrent hstepPrevious
    (hmultipliers k (by omega))
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hmultiplierDivided :=
    (div_le_div_iff_of_pos_right hrho).2 hmultiplier
  have hmultiplierDiv :
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 / params.rho ≤
        (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (LALM.multiplierErrorConstant h / params.rho) *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 / params.rho ≤
          (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound *
                (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
            LALM.multiplierErrorConstant h *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) / params.rho :=
        hmultiplierDivided
      _ = (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / params.rho) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (LALM.multiplierErrorConstant h / params.rho) *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  have hcoefficient :=
    LALM.Run.multiplierPrimalConstant_div_rho_le_beta_div_eight h params
  have hcurrent :
      2 * (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step k ω‖ ^ 2 ≤
        (params.beta / 4) * ‖run.step k ω‖ ^ 2 := by
    have htwiceCoefficient :
        2 * (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) ≤ params.beta / 4 := by
      linarith
    exact mul_le_mul_of_nonneg_right htwiceCoefficient (sq_nonneg _)
  have herrorPreviousNonneg :
      (0 : ℝ) ≤ (2 / params.beta) *
        ‖run.gradientError (k - 1) ω‖ ^ 2 := by
    positivity
  rw [run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters), run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters),
    Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta,
    augmentedLagrangianMultiplierSucc_eq run, Nat.add_sub_cancel,
    Base.lyapunovErrorConstant_def]
  nlinarith

/-- Fixed-path regularity and multiplier bounds put a
positive-index Lyapunov value above its uniform lower bound. -/
theorem pathwiseLyapunov_lowerBound_of_pathBounds
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (ω : Ω)
    (hsegmentPrevious :
      segment ℝ (run.point (k - 1) ω) (run.point k ω) ⊆ h.region)
    (hmultiplier : ‖run.multiplier k ω‖ ≤ params.multiplierBound) :
    (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) ≤ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω := by
  -- The segment endpoint is regular, and the Lyapunov correction is nonnegative.
  have hx : run.point k ω ∈ h.region := by
    have hindex : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    simpa only [hindex] using
      hsegmentPrevious (right_mem_segment ℝ _ _)
  have hlower := LALM.augmentedLagrangian_lowerBound h params.rho
    (run.point k ω) (run.multiplier k ω) params.multiplierBound
    params.spec.1.2.2.1 hx hmultiplier (NNReal.coe_nonneg _)
  have hconstantNonneg :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hcorrectionNonneg :
      0 ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
        ‖run.step (k - 1) ω‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg hrho.le) (sq_nonneg _)
  rw [lyapunovLowerBoundValue_def, run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters),
    Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta]
  linarith

/-- Fixed-path bounds at the initial step put the first
Lyapunov value below the deterministic initial potential. -/
theorem initial_pathwiseLyapunov_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b) (ω : Ω)
    (hsegment : segment ℝ (run.point 0 ω) (run.point 1 ω) ⊆ h.region)
    (hstep : ‖run.step 0 ω‖ ≤ params.delta)
    (hmultiplierZero : ‖run.multiplier 0 ω‖ ≤ params.multiplierBound)
    (hmultiplierOne : ‖run.multiplier 1 ω‖ ≤ params.multiplierBound) :
    run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω ≤ Base.initialPotentialBound h params := by
  -- Bound the objective increment and the initial constraint contribution.
  have hobjectiveIncrement :
      ‖f (run.point 1 ω) - f (run.point 0 ω)‖ ≤
        h.gradientBound * ‖run.point 1 ω - run.point 0 ω‖ := by
    apply (convex_segment (run.point 0 ω) (run.point 1 ω)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ)
    · intro u hu
      exact h.differentiableAt_objective (hsegment hu)
    · intro u hu
      simpa only [← toDual_gradient, LinearIsometryEquiv.norm_map] using
        h.norm_gradient_le u (hsegment hu)
    · exact left_mem_segment ℝ (run.point 0 ω) (run.point 1 ω)
    · exact right_mem_segment ℝ (run.point 0 ω) (run.point 1 ω)
  have hdisplacement :
      ‖run.point 1 ω - run.point 0 ω‖ = ‖run.step 0 ω‖ := by
    rw [run.point_succ 0, add_sub_cancel_left]
  have hsignedObjective :
      f (run.point 1 ω) - f (run.point 0 ω) ≤
        ‖f (run.point 1 ω) - f (run.point 0 ω)‖ := by
    simpa only [Real.norm_eq_abs] using
      le_abs_self (f (run.point 1 ω) - f (run.point 0 ω))
  have hobjective :
      f (run.point 1 ω) ≤ f x₀ + h.gradientBound * params.delta := by
    have hgradientStep :
        (h.gradientBound : ℝ) * ‖run.step 0 ω‖ ≤
          h.gradientBound * params.delta :=
      mul_le_mul_of_nonneg_left hstep (NNReal.coe_nonneg h.gradientBound)
    rw [hdisplacement] at hobjectiveIncrement
    rw [run.point_zero] at hsignedObjective hobjectiveIncrement
    linarith
  have hresidualIdentity :
      (params.rho : ℝ) • c (run.point 1 ω) =
        run.multiplier 1 ω - run.multiplier 0 ω := by
    have hupdate :
        run.multiplier 1 ω = run.multiplier 0 ω +
          (params.rho : ℝ) • c (run.point 1 ω) :=
      run.multiplier_succ 0 ω
    rw [hupdate]
    module
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hscaledResidual :
      params.rho * ‖c (run.point 1 ω)‖ ≤ 2 * params.multiplierBound := by
    calc
      params.rho * ‖c (run.point 1 ω)‖ =
          ‖(params.rho : ℝ) • c (run.point 1 ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrho]
      _ = ‖run.multiplier 1 ω - run.multiplier 0 ω‖ :=
        congrArg norm hresidualIdentity
      _ ≤ ‖run.multiplier 1 ω‖ + ‖run.multiplier 0 ω‖ := norm_sub_le _ _
      _ ≤ 2 * params.multiplierBound := by linarith
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinnerBound :
      ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ ≤
        params.multiplierBound * ‖c (run.point 1 ω)‖ := by
    calc
      ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ ≤
          ‖run.multiplier 1 ω‖ * ‖c (run.point 1 ω)‖ :=
        real_inner_le_norm _ _
      _ ≤ params.multiplierBound * ‖c (run.point 1 ω)‖ :=
        mul_le_mul_of_nonneg_right hmultiplierOne (norm_nonneg _)
  have hinnerScaled :
      params.rho * ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ ≤
        2 * params.multiplierBound ^ 2 := by
    have hinnerRho := mul_le_mul_of_nonneg_left hinnerBound hrho.le
    have hresidualBound := mul_le_mul_of_nonneg_left hscaledResidual hboundNonneg
    nlinarith
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hscaledResidualSq :
      (params.rho * ‖c (run.point 1 ω)‖) ^ 2 ≤
        (2 * params.multiplierBound) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hrho.le (norm_nonneg _))
      (mul_nonneg htwoNonneg hboundNonneg)).2 hscaledResidual
  have hconstraintContribution :
      ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ +
          params.rho / 2 * ‖c (run.point 1 ω)‖ ^ 2 ≤
        4 * params.multiplierBound ^ 2 / params.rho := by
    apply (le_div_iff₀ hrho).2
    nlinarith
  have hconstantNonneg :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hstepSq : ‖run.step 0 ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have hcorrection :
      (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step 0 ω‖ ^ 2 ≤
        (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 :=
    mul_le_mul_of_nonneg_left hstepSq
      (div_nonneg hconstantNonneg hrho.le)
  rw [run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters),
    Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta, augmentedLagrangian_def,
    Base.initialPotentialBound_def]
  norm_num only [Nat.reduceSub]
  linarith

/-- A bounded multiplier lets the Lyapunov value
control the objective at the same stochastic iterate. -/
theorem objective_le_pathwiseLyapunov_add
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hmultiplier : ‖run.multiplier k ω‖ ≤ params.multiplierBound) :
    f (run.point k ω) ≤ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω +
      params.multiplierBound ^ 2 / (2 * params.rho) := by
  -- Complete the square in the augmented-Lagrangian constraint terms.
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinner :
      -(‖run.multiplier k ω‖ * ‖c (run.point k ω)‖) ≤
        ⟪run.multiplier k ω, c (run.point k ω)⟫_ℝ :=
    neg_le_of_abs_le
      (abs_real_inner_le_norm (run.multiplier k ω) (c (run.point k ω)))
  have hyoung :
      2 * ‖c (run.point k ω)‖ * ‖run.multiplier k ω‖ ≤
        params.rho * ‖c (run.point k ω)‖ ^ 2 +
          (params.rho : ℝ)⁻¹ * ‖run.multiplier k ω‖ ^ 2 :=
    two_mul_le_add_mul_sq hrho
  have hyoungHalf :
      ‖run.multiplier k ω‖ * ‖c (run.point k ω)‖ ≤
        params.rho / 2 * ‖c (run.point k ω)‖ ^ 2 +
          ‖run.multiplier k ω‖ ^ 2 / (2 * params.rho) := by
    have hdivided :=
      div_le_div_of_nonneg_right hyoung (by norm_num : (0 : ℝ) ≤ 2)
    calc
      ‖run.multiplier k ω‖ * ‖c (run.point k ω)‖ =
          (2 * ‖c (run.point k ω)‖ * ‖run.multiplier k ω‖) / 2 := by ring
      _ ≤ (params.rho * ‖c (run.point k ω)‖ ^ 2 +
          (params.rho : ℝ)⁻¹ * ‖run.multiplier k ω‖ ^ 2) / 2 := hdivided
      _ = params.rho / 2 * ‖c (run.point k ω)‖ ^ 2 +
          ‖run.multiplier k ω‖ ^ 2 / (2 * params.rho) := by
        field_simp [hrho.ne']
  have hmultiplierSq :
      ‖run.multiplier k ω‖ ^ 2 ≤ (params.multiplierBound : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hboundNonneg).2 hmultiplier
  have hmultiplierDiv :
      ‖run.multiplier k ω‖ ^ 2 / (2 * (params.rho : ℝ)) ≤
        (params.multiplierBound : ℝ) ^ 2 / (2 * params.rho) :=
    (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hrho)).2 hmultiplierSq
  have hconstraintLower :
      -(params.multiplierBound ^ 2 / (2 * (params.rho : ℝ))) ≤
        ⟪run.multiplier k ω, c (run.point k ω)⟫_ℝ +
          params.rho / 2 * ‖c (run.point k ω)‖ ^ 2 := by
    linarith
  -- The remaining Lyapunov correction is nonnegative.
  have hconstantNonneg :
      0 ≤ LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.multiplierPrimalConstant_def]
    positivity
  have hcorrectionNonneg :
      0 ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
        ‖run.step (k - 1) ω‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg hrho.le) (sq_nonneg _)
  rw [run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters),
    Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta, augmentedLagrangian_def]
  linarith

/-- The pathwise stochastic Lyapunov value decreases by a
quarter-step term up to two consecutive projected-gradient errors. -/
theorem baseLyapunovDescent
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) (ω : Ω) :
    run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω ≤
      run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - (params.beta / 4) * ‖run.step k ω‖ ^ 2 +
        Base.lyapunovErrorConstant h params *
          (‖run.gradientError k ω‖ ^ 2 + ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  have hlagrangian := run.baseAugmentedLagrangianDescent h_admissible hk ω
  have hmultiplier :=
    run.norm_multiplier_increment_sq_le h_admissible hk_pos hk ω
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hmultiplierDivided :=
    (div_le_div_iff_of_pos_right hρ).2 hmultiplier
  have hmultiplierDiv :
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 / params.rho ≤
        (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (multiplierErrorConstant h / params.rho) *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 / params.rho ≤
          (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound *
                (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
            multiplierErrorConstant h *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) / params.rho :=
        hmultiplierDivided
      _ = (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / params.rho) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (multiplierErrorConstant h / params.rho) *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  have hcoefficient := LALM.Run.multiplierPrimalConstant_div_rho_le_beta_div_eight h params
  have hcurrent :
      2 * (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step k ω‖ ^ 2 ≤
        (params.beta / 4) * ‖run.step k ω‖ ^ 2 := by
    have htwiceCoefficient :
        2 * (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) ≤ params.beta / 4 := by
      linarith
    exact mul_le_mul_of_nonneg_right htwiceCoefficient (sq_nonneg _)
  have herrorPreviousNonneg :
      (0 : ℝ) ≤ (2 / params.beta) * ‖run.gradientError (k - 1) ω‖ ^ 2 := by
    positivity
  rw [run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters), run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters),
    Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta,
    augmentedLagrangianMultiplierSucc_eq run, Nat.add_sub_cancel,
    Base.lyapunovErrorConstant_def]
  nlinarith

/-- Every positive-index stochastic Lyapunov value in
an admissible prefix is at least the uniform lower bound. -/
private lemma lyapunovLowerBound_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k ≤ N) (ω : Ω) :
    lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho ≤ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω := by
  have hkPrevious : k - 1 < N := by omega
  have hsegment :=
    (run.isAdmissiblePrefix_iff N).1 h_admissible (k - 1) hkPrevious ω
  have hx : run.point k ω ∈ h.region := by
    simpa only [Nat.sub_add_cancel hk_pos] using
      hsegment (right_mem_segment ℝ
        (run.point (k - 1) ω) (run.point ((k - 1) + 1) ω))
  have hnormBounds := admissiblePrefix_bounds run N h_admissible
  have hmultiplier := hnormBounds.2 k hk ω
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hlower := LALM.augmentedLagrangian_lowerBound h params.rho
    (run.point k ω) (run.multiplier k ω) params.multiplierBound hρ hx
    hmultiplier hboundNonneg
  have hconstantNonneg :
      0 ≤ _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [_root_.LALM.multiplierPrimalConstant_def]
    positivity
  have hcorrectionNonneg :
      0 ≤ (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step (k - 1) ω‖ ^ 2 :=
    mul_nonneg (div_nonneg hconstantNonneg hρ.le) (sq_nonneg _)
  rw [lyapunovLowerBoundValue_def, run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters),
    Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta]
  linarith

/-- The first stochastic Lyapunov value is bounded by
the deterministic initial potential on every admissible sample path. -/
private lemma lyapunovOne_le_initialPotentialBound
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N : ℕ} (hN : 1 ≤ N) (h_admissible : run.IsAdmissiblePrefix N)
    (ω : Ω) :
    run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω ≤ Base.initialPotentialBound h params := by
  have hzeroLt : 0 < N := by omega
  have hsegment :=
    (run.isAdmissiblePrefix_iff N).1 h_admissible 0 hzeroLt ω
  have hnormBounds := admissiblePrefix_bounds run N h_admissible
  have hstep := hnormBounds.1 0 hzeroLt ω
  have hmultiplierZero := hnormBounds.2 0 (Nat.zero_le N) ω
  have hmultiplierOne := hnormBounds.2 1 hN ω
  have hobjectiveIncrement :
      ‖f (run.point 1 ω) - f (run.point 0 ω)‖ ≤
        h.gradientBound * ‖run.point 1 ω - run.point 0 ω‖ := by
    apply (convex_segment (run.point 0 ω) (run.point 1 ω)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ)
    · intro u hu
      exact h.differentiableAt_objective (hsegment hu)
    · intro u hu
      simpa only [← toDual_gradient, LinearIsometryEquiv.norm_map] using
        h.norm_gradient_le u (hsegment hu)
    · exact left_mem_segment ℝ (run.point 0 ω) (run.point 1 ω)
    · exact right_mem_segment ℝ (run.point 0 ω) (run.point 1 ω)
  have hdisplacement :
      ‖run.point 1 ω - run.point 0 ω‖ = ‖run.step 0 ω‖ := by
    rw [run.point_succ 0, add_sub_cancel_left]
  have hsignedObjective :
      f (run.point 1 ω) - f (run.point 0 ω) ≤
        ‖f (run.point 1 ω) - f (run.point 0 ω)‖ := by
    simpa only [Real.norm_eq_abs] using
      le_abs_self (f (run.point 1 ω) - f (run.point 0 ω))
  have hobjective :
      f (run.point 1 ω) ≤ f x₀ + h.gradientBound * params.delta := by
    have hgradientStep :
        (h.gradientBound : ℝ) * ‖run.step 0 ω‖ ≤
          h.gradientBound * params.delta :=
      mul_le_mul_of_nonneg_left hstep (NNReal.coe_nonneg h.gradientBound)
    rw [hdisplacement] at hobjectiveIncrement
    rw [run.point_zero] at hsignedObjective hobjectiveIncrement
    linarith
  have hresidualIdentity :
      (params.rho : ℝ) • c (run.point 1 ω) =
        run.multiplier 1 ω - run.multiplier 0 ω := by
    have hupdate :
        run.multiplier 1 ω = run.multiplier 0 ω +
          (params.rho : ℝ) • c (run.point 1 ω) :=
      run.multiplier_succ 0 ω
    rw [hupdate]
    module
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hscaledResidual :
      params.rho * ‖c (run.point 1 ω)‖ ≤ 2 * params.multiplierBound := by
    calc
      params.rho * ‖c (run.point 1 ω)‖ =
          ‖(params.rho : ℝ) • c (run.point 1 ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      _ = ‖run.multiplier 1 ω - run.multiplier 0 ω‖ :=
        congrArg norm hresidualIdentity
      _ ≤ ‖run.multiplier 1 ω‖ + ‖run.multiplier 0 ω‖ := norm_sub_le _ _
      _ ≤ 2 * params.multiplierBound := by linarith
  have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
  have hinnerBound :
      ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ ≤
        params.multiplierBound * ‖c (run.point 1 ω)‖ := by
    calc
      ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ ≤
          ‖run.multiplier 1 ω‖ * ‖c (run.point 1 ω)‖ :=
        real_inner_le_norm _ _
      _ ≤ params.multiplierBound * ‖c (run.point 1 ω)‖ :=
        mul_le_mul_of_nonneg_right hmultiplierOne (norm_nonneg _)
  have hinnerScaled :
      params.rho * ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ ≤
        2 * params.multiplierBound ^ 2 := by
    have hinnerRho := mul_le_mul_of_nonneg_left hinnerBound hρ.le
    have hresidualBound := mul_le_mul_of_nonneg_left hscaledResidual hboundNonneg
    nlinarith
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hscaledResidualSq :
      (params.rho * ‖c (run.point 1 ω)‖) ^ 2 ≤
        (2 * params.multiplierBound) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hρ.le (norm_nonneg _))
      (mul_nonneg htwoNonneg hboundNonneg)).2 hscaledResidual
  have hconstraintContribution :
      ⟪run.multiplier 1 ω, c (run.point 1 ω)⟫_ℝ +
          params.rho / 2 * ‖c (run.point 1 ω)‖ ^ 2 ≤
        4 * params.multiplierBound ^ 2 / params.rho := by
    apply (le_div_iff₀ hρ).2
    nlinarith
  have hconstantNonneg :
      0 ≤ _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [_root_.LALM.multiplierPrimalConstant_def]
    positivity
  have hstepSq : ‖run.step 0 ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have hcorrection :
      (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * ‖run.step 0 ω‖ ^ 2 ≤
        (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) * params.delta ^ 2 :=
    mul_le_mul_of_nonneg_left hstepSq (div_nonneg hconstantNonneg hρ.le)
  rw [run.pathwiseLyapunov_def (coeff := _root_.LALM.Parameters.positivePenaltyParameters), Base.positivePenaltyParameters_rho,
    Base.positivePenaltyParameters_beta, augmentedLagrangian_def, Base.initialPotentialBound_def]
  norm_num only [Nat.reduceSub]
  linarith

/-- Pathwise Lyapunov telescoping bounds all primal
step squares by the initial allowance and accumulated gradient errors. -/
theorem sum_step_sq_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K)
    (ω : Ω) :
    ∑ k ∈ Finset.range K, ‖run.step k ω‖ ^ 2 ≤
      Base.initialStepBound h params + Base.errorStepConstant h params *
        ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by
  have hdescent :
      (∑ k ∈ Finset.Ico 1 K,
          (params.beta / 4) * ‖run.step k ω‖ ^ 2) ≤
        ∑ k ∈ Finset.Ico 1 K,
          ((run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω) +
            Base.lyapunovErrorConstant h params *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Ico.mp hk
    have hstep := run.baseLyapunovDescent h_admissible hkBounds.1 hkBounds.2 ω
    linarith
  have htelescope :
      (∑ k ∈ Finset.Ico 1 K,
          (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound k ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω)) =
        run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound K ω := by
    have hendpointLeft : 1 + (K - 1) = K := by omega
    have hendpointRight : K - 1 + 1 = K := by omega
    rw [Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hendpointRight] using
      (Finset.sum_range_sub' (fun k ↦ run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound (k + 1) ω) (K - 1))
  have hcurrentSubset : Finset.Ico 1 K ⊆ Finset.range K := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hcurrentErrors :
      (∑ k ∈ Finset.Ico 1 K, ‖run.gradientError k ω‖ ^ 2) ≤
        ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hcurrentSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k ω‖)
  have hpreviousErrorEq :
      (∑ k ∈ Finset.Ico 1 K, ‖run.gradientError (k - 1) ω‖ ^ 2) =
        ∑ j ∈ Finset.range (K - 1), ‖run.gradientError j ω‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hindex : 1 + j - 1 = j := by omega
    rw [hindex]
  have hpreviousSubset : Finset.range (K - 1) ⊆ Finset.range K := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hpreviousErrors :
      (∑ k ∈ Finset.Ico 1 K, ‖run.gradientError (k - 1) ω‖ ^ 2) ≤
        ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by
    rw [hpreviousErrorEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpreviousSubset
      (fun k _ _ ↦ sq_nonneg ‖run.gradientError k ω‖)
  have hadjacentErrors :
      (∑ k ∈ Finset.Ico 1 K,
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2)) ≤
        2 * ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htelescope,
    ← Finset.mul_sum] at hdescent
  have hOne : 1 ≤ K := by omega
  have hzeroLt : 0 < K := by omega
  have hlower := lyapunovLowerBound_le run h_admissible hOne (Nat.le_refl K) ω
  have herrorCoefficientNonneg : 0 ≤ Base.lyapunovErrorConstant h params := by
    rw [Base.lyapunovErrorConstant_def, multiplierErrorConstant_def]
    positivity
  have herrorContribution :=
    mul_le_mul_of_nonneg_left hadjacentErrors herrorCoefficientNonneg
  have henergy :
      (params.beta / 4) *
          (∑ k ∈ Finset.Ico 1 K, ‖run.step k ω‖ ^ 2) ≤
        run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho +
          2 * Base.lyapunovErrorConstant h params *
            ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by
    nlinarith
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hscalingNonneg : 0 ≤ 4 / (params.beta : ℝ) := by positivity
  have hsumIco :
      (∑ k ∈ Finset.Ico 1 K, ‖run.step k ω‖ ^ 2) ≤
        4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta +
          (8 * Base.lyapunovErrorConstant h params / params.beta) *
            ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by
    calc
      (∑ k ∈ Finset.Ico 1 K, ‖run.step k ω‖ ^ 2) =
          (4 / params.beta) *
            ((params.beta / 4) *
              ∑ k ∈ Finset.Ico 1 K, ‖run.step k ω‖ ^ 2) := by
        field_simp [hbeta.ne']
      _ ≤ (4 / params.beta) *
          (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho +
            2 * Base.lyapunovErrorConstant h params *
              ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left henergy hscalingNonneg
      _ = 4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
            params.beta +
          (8 * Base.lyapunovErrorConstant h params / params.beta) *
            ∑ k ∈ Finset.range K, ‖run.gradientError k ω‖ ^ 2 := by ring
  have hupper := lyapunovOne_le_initialPotentialBound run hOne h_admissible ω
  have hgap := sub_le_sub_right hupper (lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho)
  have hgapScaled := mul_le_mul_of_nonneg_left hgap hscalingNonneg
  have hgapScaledNormalized :
      4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta ≤
        4 * (Base.initialPotentialBound h params -
          lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta := by
    calc
      4 * (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta =
          (4 / params.beta) *
            (run.pathwiseLyapunov (coeff := _root_.LALM.Parameters.positivePenaltyParameters) params.delta params.multiplierBound 1 ω - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) := by ring
      _ ≤ (4 / params.beta) *
          (Base.initialPotentialBound h params -
            lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) := hgapScaled
      _ = 4 * (Base.initialPotentialBound h params -
          lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta := by ring
  have hnormBounds := admissiblePrefix_bounds run K h_admissible
  have hstepZero := hnormBounds.1 0 hzeroLt ω
  have hstepZeroSq :
      ‖run.step 0 ω‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstepZero
  have hdecomposition :
      (∑ k ∈ Finset.range K, ‖run.step k ω‖ ^ 2) =
        ‖run.step 0 ω‖ ^ 2 +
          ∑ k ∈ Finset.Ico 1 K, ‖run.step k ω‖ ^ 2 := by
    rw [Finset.sum_Ico_eq_sub _ hOne]
    simp
  rw [hdecomposition, Base.initialStepBound_def, Base.errorStepConstant_def]
  linarith

/-- The initial accumulated-step allowance is
nonnegative on every admissible prefix of length at least two. -/
theorem initialStepBound_nonneg
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (K : ℕ) (hK : 2 ≤ K) (h_admissible : run.IsAdmissiblePrefix K) :
    0 ≤ Base.initialStepBound h params := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure ℙ
  have hOne : 1 ≤ K := by omega
  have hlower := lyapunovLowerBound_le run h_admissible (Nat.le_refl 1) hOne ω
  have hupper := lyapunovOne_le_initialPotentialBound run hOne h_admissible ω
  have hgap :
      0 ≤ Base.initialPotentialBound h params - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho := by
    linarith
  rw [Base.initialStepBound_def]
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  positivity

end LALM.StochasticRun.Trajectory

end
