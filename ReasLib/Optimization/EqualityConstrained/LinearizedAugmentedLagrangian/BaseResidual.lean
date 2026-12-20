/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.KKT
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseStep
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ComparisonConstants
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.TransitionLyapunov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKT residual bounds for base LALM steps

For a bounded base transition, the optimality equation of the quadratic model bounds
endpoint KKT stationarity by a constant times the step norm plus the gradient-estimation
error. The multiplier update expresses squared feasibility as the squared multiplier
increment divided by the squared penalty parameter.

For two consecutive bounded transitions, these estimates bound the squared KKT residual
at the second endpoint by a common constant times the sum of the two squared step norms
and the two squared gradient-estimation errors.
-/

public section

open scoped InnerProductSpace LALM NNReal

namespace LALM.FiniteStopped

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}

/-- One bounded base transition controls KKT
stationarity at its endpoint by the current step and estimator error. -/
theorem normBaseStationarityNext_le_of_transitionBounds
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (g p : EuclideanSpace ℝ (Fin n))
    (hminimizes : IsMinOn
      (LALM.stepModelWithGradient c g params.rho params.beta x multiplier)
        Set.univ p)
    (hsegment : segment ℝ x (x + p) ⊆ h.region)
    (hstep : ‖p‖ ≤ params.delta)
    (hmultiplier :
      ‖baseNextMultiplier c params.rho x multiplier p‖ ≤
        params.multiplierBound) :
    ‖KKT.stationarity f c (x + p)
        (baseNextMultiplier c params.rho x multiplier p)‖ ≤
      LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖p‖ +
        ‖g - gradient f x‖ := by
  have hx : x ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hxNext : x + p ∈ h.region := hsegment (right_mem_segment ℝ _ _)
  have herror := normScaledBaseConstraintGradientError_le h params x p hsegment hstep
  have hnormal := basePerturbedMultiplierIdentity_of_minimizes c g params.rho
    params.beta x multiplier p hminimizes
  have hstationarityIdentity :
      KKT.stationarity f c (x + p)
          (baseNextMultiplier c params.rho x multiplier p) =
        ((-(params.beta : ℝ) • p +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
              (baseLinearizationError c x p)) +
          (gradient f (x + p) - gradient f x) +
          (EqualityConstrained.constraintGradient c (x + p) -
            EqualityConstrained.constraintGradient c x)
              (baseNextMultiplier c params.rho x multiplier p)) -
            (g - gradient f x) := by
    rw [KKT.stationarity_def]
    simp only [sub_apply]
    linear_combination (norm := module) hnormal
  have hpointDistance : dist (x + p) x = ‖p‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (x + p) - gradient f x‖ ≤
        h.gradientLipschitz * ‖p‖ := by
    calc
      ‖gradient f (x + p) - gradient f x‖ =
          dist (gradient f (x + p)) (gradient f x) := (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz * dist (x + p) x :=
        h.lipschitzOn_gradient.dist_le_mul (x + p) hxNext x hx
      _ = h.gradientLipschitz * ‖p‖ := by rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x‖ ≤
        h.constraintGradientLipschitz * ‖p‖ := by
    calc
      ‖EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x‖ =
          dist (EqualityConstrained.constraintGradient c (x + p))
            (EqualityConstrained.constraintGradient c x) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.constraintGradientLipschitz * dist (x + p) x :=
        h.lipschitzOn_constraintGradient.dist_le_mul (x + p) hxNext x hx
      _ = h.constraintGradientLipschitz * ‖p‖ := by rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x)
            (baseNextMultiplier c params.rho x multiplier p)‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound * ‖p‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x)
            (baseNextMultiplier c params.rho x multiplier p)‖ ≤
          ‖EqualityConstrained.constraintGradient c (x + p) -
            EqualityConstrained.constraintGradient c x‖ *
              ‖baseNextMultiplier c params.rho x multiplier p‖ :=
        (EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x).le_opNorm _
      _ ≤ (h.constraintGradientLipschitz * ‖p‖) *
          params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound * ‖p‖ := by
        ring
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hproximalError :
      ‖-(params.beta : ℝ) • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)‖ ≤
        LALM.primalConstant h params.delta params.beta params.rho * ‖p‖ := by
    calc
      ‖-(params.beta : ℝ) • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)‖ ≤
          ‖-(params.beta : ℝ) • p‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
              (baseLinearizationError c x p)‖ := norm_add_le _ _
      _ = params.beta * ‖p‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hbeta]
      _ ≤ params.beta * ‖p‖ +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            params.delta * ‖p‖ := add_le_add_right herror _
      _ = LALM.primalConstant h params.delta params.beta params.rho * ‖p‖ := by
        rw [LALM.primalConstant_def]
        ring
  have hdeterministic :
      ‖(-(params.beta : ℝ) • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)) +
        (gradient f (x + p) - gradient f x) +
        (EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x)
            (baseNextMultiplier c params.rho x multiplier p)‖ ≤
      LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖p‖ := by
    calc
      ‖(-(params.beta : ℝ) • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)) +
        (gradient f (x + p) - gradient f x) +
        (EqualityConstrained.constraintGradient c (x + p) -
          EqualityConstrained.constraintGradient c x)
            (baseNextMultiplier c params.rho x multiplier p)‖ ≤
          ‖-(params.beta : ℝ) • p +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
              (baseLinearizationError c x p)‖ +
          ‖gradient f (x + p) - gradient f x‖ +
          ‖(EqualityConstrained.constraintGradient c (x + p) -
            EqualityConstrained.constraintGradient c x)
              (baseNextMultiplier c params.rho x multiplier p)‖ := by
        have hfirst := norm_add_le
          (-(params.beta : ℝ) • p +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
              (baseLinearizationError c x p))
          (gradient f (x + p) - gradient f x)
        have hsecond := norm_add_le
          ((-(params.beta : ℝ) • p +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
                (baseLinearizationError c x p)) +
            (gradient f (x + p) - gradient f x))
          ((EqualityConstrained.constraintGradient c (x + p) -
            EqualityConstrained.constraintGradient c x)
              (baseNextMultiplier c params.rho x multiplier p))
        linarith
      _ ≤ LALM.primalConstant h params.delta params.beta params.rho * ‖p‖ +
          h.gradientLipschitz * ‖p‖ +
          h.constraintGradientLipschitz * params.multiplierBound * ‖p‖ :=
        add_le_add (add_le_add hproximalError hgradientDifference) hoperatorApplied
      _ = LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖p‖ := by
        rw [LALM.primalComparisonConstant_def]
        ring
  rw [hstationarityIdentity]
  exact (norm_sub_le _ _).trans (add_le_add hdeterministic (le_refl _))

/-- The base multiplier update identifies squared
constraint feasibility with the penalty-scaled multiplier increment. -/
theorem baseConstraintNormSq_eq_multiplierIncrementNormSqDiv
    (params : LALM.Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖c (x + p)‖ ^ 2 =
      ‖baseNextMultiplier c params.rho x multiplier p - multiplier‖ ^ 2 /
        (params.rho : ℝ) ^ 2 := by
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  rw [baseNextMultiplier_def, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hrho]
  field_simp [hrho.ne']

/-- Adjacent bounded base transitions control the squared KKT
residual by the two step energies and the two estimator-error energies. -/
theorem baseKKTResidualSquare_le_of_adjacentTransitions
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (previousPoint currentPoint : EuclideanSpace ℝ (Fin n))
    (previousMultiplier currentMultiplier : EuclideanSpace ℝ (Fin m))
    (previousGradient currentGradient previousStep currentStep :
      EuclideanSpace ℝ (Fin n))
    (hpreviousMinimizes : IsMinOn
      (LALM.stepModelWithGradient c previousGradient params.rho params.beta
        previousPoint previousMultiplier) Set.univ previousStep)
    (hcurrentMinimizes : IsMinOn
      (LALM.stepModelWithGradient c currentGradient params.rho params.beta
        currentPoint currentMultiplier) Set.univ currentStep)
    (hpoint : currentPoint = previousPoint + previousStep)
    (hmultiplier : currentMultiplier =
      baseNextMultiplier c params.rho previousPoint previousMultiplier previousStep)
    (hsegmentPrevious : segment ℝ previousPoint
      (previousPoint + previousStep) ⊆ h.region)
    (hsegmentCurrent : segment ℝ currentPoint
      (currentPoint + currentStep) ⊆ h.region)
    (hstepPrevious : ‖previousStep‖ ≤ params.delta)
    (hstepCurrent : ‖currentStep‖ ≤ params.delta)
    (hmultiplierCurrent : ‖currentMultiplier‖ ≤ params.multiplierBound)
    (hmultiplierNext :
      ‖baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep‖ ≤
        params.multiplierBound) :
    KKT.residual f c (currentPoint + currentStep)
        (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep) ^ 2 ≤
      LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2 +
          ‖currentGradient - gradient f currentPoint‖ ^ 2 +
          ‖previousGradient - gradient f previousPoint‖ ^ 2) := by
  have hxCurrent : currentPoint ∈ h.region :=
    hsegmentCurrent (left_mem_segment ℝ _ _)
  have hstationarity := normBaseStationarityNext_le_of_transitionBounds
    h params currentPoint currentMultiplier currentGradient currentStep
      hcurrentMinimizes hsegmentCurrent hstepCurrent hmultiplierNext
  have hcomparisonNonneg :
      0 ≤ LALM.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.primalComparisonConstant_def, LALM.primalConstant_def]
    positivity
  have hstationarityRightNonneg :
      0 ≤ LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖currentStep‖ +
        ‖currentGradient - gradient f currentPoint‖ :=
    add_nonneg (mul_nonneg hcomparisonNonneg (norm_nonneg _)) (norm_nonneg _)
  have hstationaritySquared :
      ‖KKT.stationarity f c (currentPoint + currentStep)
          (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep)‖ ^ 2 ≤
        (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖currentStep‖ +
          ‖currentGradient - gradient f currentPoint‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hstationarityRightNonneg).2 hstationarity
  have hstationaritySquare :
      ‖KKT.stationarity f c (currentPoint + currentStep)
          (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep)‖ ^ 2 ≤
        2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 * ‖currentStep‖ ^ 2 +
          2 * ‖currentGradient - gradient f currentPoint‖ ^ 2 := by
    calc
      _ ≤ (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖currentStep‖ +
          ‖currentGradient - gradient f currentPoint‖) ^ 2 := hstationaritySquared
      _ ≤ 2 * (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖currentStep‖) ^ 2 +
          2 * ‖currentGradient - gradient f currentPoint‖ ^ 2 := by
        nlinarith [sq_nonneg
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖currentStep‖ -
            ‖currentGradient - gradient f currentPoint‖)]
      _ = 2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 * ‖currentStep‖ ^ 2 +
          2 * ‖currentGradient - gradient f currentPoint‖ ^ 2 := by ring
  have hconstraintGradient :=
    normBaseConstraintGradientMultiplierIncrement_le_of_adjacentTransitions
      (f := f) (c := c) h params previousPoint currentPoint
      previousMultiplier currentMultiplier previousGradient currentGradient
      previousStep currentStep hpreviousMinimizes hcurrentMinimizes hpoint hmultiplier
      hsegmentPrevious hsegmentCurrent hstepPrevious hstepCurrent hmultiplierCurrent
  have hmultiplierIncrement :=
    normBaseMultiplierIncrementSquare_le_of_constraintGradientBound
      h params currentPoint
      (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep -
        currentMultiplier)
      currentStep previousStep
      (currentGradient - gradient f currentPoint)
      (previousGradient - gradient f previousPoint)
      hxCurrent hconstraintGradient
  have hfeasibility :
      ‖c (currentPoint + currentStep)‖ ^ 2 ≤
        LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 *
          (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
        LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
          (‖currentGradient - gradient f currentPoint‖ ^ 2 +
            ‖previousGradient - gradient f previousPoint‖ ^ 2) := by
    calc
      ‖c (currentPoint + currentStep)‖ ^ 2 =
          ‖baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep -
            currentMultiplier‖ ^ 2 / (params.rho : ℝ) ^ 2 :=
        baseConstraintNormSq_eq_multiplierIncrementNormSqDiv params
          currentPoint currentMultiplier currentStep
      _ ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound * (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
            LALM.multiplierErrorConstant h *
              (‖currentGradient - gradient f currentPoint‖ ^ 2 +
                ‖previousGradient - gradient f previousPoint‖ ^ 2)) /
              (params.rho : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmultiplierIncrement (sq_nonneg _)
      _ = LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 *
          (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
        LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
          (‖currentGradient - gradient f currentPoint‖ ^ 2 +
            ‖previousGradient - gradient f previousPoint‖ ^ 2) := by ring
  have hprimalCoefficient :
      2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 +
          LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 ≤
        LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound := by
    rw [LALM.stochasticResidualConstant_def]
    exact le_max_left _ _
  have herrorCoefficient :
      2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 ≤
        LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound := by
    rw [LALM.stochasticResidualConstant_def]
    exact le_max_right _ _
  have hstepSumNonneg :
      0 ≤ ‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have herrorSumNonneg :
      0 ≤ ‖currentGradient - gradient f currentPoint‖ ^ 2 +
        ‖previousGradient - gradient f previousPoint‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hstationarityExpanded :
      ‖KKT.stationarity f c (currentPoint + currentStep)
          (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep)‖ ^ 2 ≤
        2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 *
          (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
        2 * (‖currentGradient - gradient f currentPoint‖ ^ 2 +
          ‖previousGradient - gradient f previousPoint‖ ^ 2) := by
    calc
      _ ≤ 2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 * ‖currentStep‖ ^ 2 +
          2 * ‖currentGradient - gradient f currentPoint‖ ^ 2 := hstationaritySquare
      _ ≤ _ := by
        have htwo : (0 : ℝ) ≤ 2 := by norm_num
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _))
            (mul_nonneg htwo (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) htwo)
  calc
    KKT.residual f c (currentPoint + currentStep)
        (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep) ^ 2 =
        ‖KKT.stationarity f c (currentPoint + currentStep)
            (baseNextMultiplier c params.rho currentPoint currentMultiplier currentStep)‖ ^ 2 +
          ‖c (currentPoint + currentStep)‖ ^ 2 := by
      rw [KKT.residual_def,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ (2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 +
            LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2) *
          (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
        (2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
          (‖currentGradient - gradient f currentPoint‖ ^ 2 +
            ‖previousGradient - gradient f previousPoint‖ ^ 2) := by
      calc
        _ ≤ (2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2 *
              (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
            2 * (‖currentGradient - gradient f currentPoint‖ ^ 2 +
              ‖previousGradient - gradient f previousPoint‖ ^ 2)) +
            (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2 *
              (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
            LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
              (‖currentGradient - gradient f currentPoint‖ ^ 2 +
                ‖previousGradient - gradient f previousPoint‖ ^ 2)) :=
          add_le_add hstationarityExpanded hfeasibility
        _ = _ := by ring
    _ ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
      LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖currentGradient - gradient f currentPoint‖ ^ 2 +
          ‖previousGradient - gradient f previousPoint‖ ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hprimalCoefficient hstepSumNonneg)
        (mul_le_mul_of_nonneg_right herrorCoefficient herrorSumNonneg)
    _ = LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2 +
          ‖currentGradient - gradient f currentPoint‖ ^ 2 +
          ‖previousGradient - gradient f previousPoint‖ ^ 2) := by ring

end LALM.FiniteStopped

end
