/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticPrefixBounds
public import ReasLib.Analysis.Real.FiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplier increments in stochastic corrected LALM

Subtracting the supplied-gradient optimality equations at adjacent
transitions gives an identity for the image of a multiplier increment under
the constraint gradient. Admissibility and the step and multiplier bounds
control this image by the adjacent base steps and gradient errors.

The regularity lower bound for the constraint gradient then controls the
squared multiplier increment by weighted sums of the current and previous
squared step and error norms. The estimate holds pathwise at positive
indices of an admissible stochastic prefix.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- Subtracting two adjacent explicit-gradient
optimality identities exposes the corrected multiplier increment. -/
theorem constraintGradientMultiplierIncrement_eq
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ)
    (previousPoint currentPoint previousGradient currentGradient
      previousStep currentStep : EuclideanSpace ℝ (Fin n))
    (previousMultiplier currentMultiplier : EuclideanSpace ℝ (Fin m))
    (hpreviousMinimizes : IsMinOn
      (LALM.stepModelWithGradient c previousGradient rho beta previousPoint
        previousMultiplier) Set.univ previousStep)
    (hcurrentMinimizes : IsMinOn
      (LALM.stepModelWithGradient c currentGradient rho beta currentPoint
        currentMultiplier) Set.univ currentStep)
    (hmultiplier : currentMultiplier =
      nextMultiplier c rho previousPoint previousMultiplier previousStep) :
    EqualityConstrained.constraintGradient c currentPoint
        (nextMultiplier c rho currentPoint currentMultiplier currentStep -
          currentMultiplier) =
      (-beta • currentStep + rho • EqualityConstrained.constraintGradient c
          currentPoint (error c currentPoint currentStep)) +
        (beta • previousStep - rho • EqualityConstrained.constraintGradient c
          previousPoint (error c previousPoint previousStep)) +
        (gradient f previousPoint - gradient f currentPoint) +
        (EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint) currentMultiplier +
        ((previousGradient - gradient f previousPoint) -
          (currentGradient - gradient f currentPoint)) := by
  have hcurrent := perturbedMultiplierIdentityWithGradient currentGradient rho beta
    currentPoint currentMultiplier currentStep hcurrentMinimizes
  have hprevious := perturbedMultiplierIdentityWithGradient previousGradient rho beta
    previousPoint previousMultiplier previousStep hpreviousMinimizes
  rw [← hmultiplier] at hprevious
  simp only [map_sub, sub_apply]
  linear_combination (norm := module) hcurrent - hprevious

/-- Local admissibility and two adjacent model
minimizers control the constraint-gradient image of a multiplier increment. -/
theorem normConstraintGradientMultiplierIncrement_le_of_transitions
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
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
    (hpoint : currentPoint = nextPoint c previousPoint previousStep)
    (hmultiplier : currentMultiplier =
      nextMultiplier c params.rho previousPoint previousMultiplier previousStep)
    (hadmPrevious : IsAdmissible h previousPoint previousStep)
    (hadmCurrent : IsAdmissible h currentPoint currentStep)
    (hstepPrevious : ‖previousStep‖ ≤ params.delta)
    (hstepCurrent : ‖currentStep‖ ≤ params.delta)
    (hmultiplierBound : ‖currentMultiplier‖ ≤ params.multiplierBound) :
    ‖EqualityConstrained.constraintGradient c currentPoint
        (nextMultiplier c params.rho currentPoint currentMultiplier currentStep -
          currentMultiplier)‖ ≤
      primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖previousStep‖ +
        ‖currentGradient - gradient f currentPoint‖ +
        ‖previousGradient - gradient f previousPoint‖ := by
  have hxCurrent := base_mem_region h currentPoint currentStep hadmCurrent
  have hxPrevious := base_mem_region h previousPoint previousStep hadmPrevious
  have herrorCurrent := normScaledConstraintGradientError_le_mul_norm h params
    currentPoint currentStep hadmCurrent hstepCurrent
  have herrorPrevious := normScaledConstraintGradientError_le_mul_norm h params
    previousPoint previousStep hadmPrevious hstepPrevious
  have hpointDisplacement :
      ‖currentPoint - previousPoint‖ ≤
        displacementFactor h params.delta * ‖previousStep‖ := by
    have hdisplacement := displacement_le h params.delta previousPoint previousStep
      hadmPrevious hstepPrevious
    rw [← hpoint] at hdisplacement
    exact hdisplacement
  have hgradientDifference :
      ‖gradient f previousPoint - gradient f currentPoint‖ ≤
        h.gradientLipschitz * displacementFactor h params.delta *
          ‖previousStep‖ := by
    have hlipschitz :
        ‖gradient f previousPoint - gradient f currentPoint‖ ≤
          h.gradientLipschitz * ‖currentPoint - previousPoint‖ := by
      calc
        ‖gradient f previousPoint - gradient f currentPoint‖ =
            dist (gradient f previousPoint) (gradient f currentPoint) :=
          (dist_eq_norm _ _).symm
        _ ≤ h.gradientLipschitz *
            dist previousPoint currentPoint :=
          h.lipschitzOn_gradient.dist_le_mul previousPoint hxPrevious
            currentPoint hxCurrent
        _ = h.gradientLipschitz * ‖currentPoint - previousPoint‖ := by
          rw [dist_eq_norm, norm_sub_rev]
    calc
      ‖gradient f previousPoint - gradient f currentPoint‖ ≤
          h.gradientLipschitz * ‖currentPoint - previousPoint‖ := hlipschitz
      _ ≤ h.gradientLipschitz *
          (displacementFactor h params.delta * ‖previousStep‖) :=
        mul_le_mul_of_nonneg_left hpointDisplacement (NNReal.coe_nonneg _)
      _ = h.gradientLipschitz * displacementFactor h params.delta *
          ‖previousStep‖ := by
        ring
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint‖ ≤
        h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖previousStep‖ := by
    have hlipschitz :
        ‖EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint‖ ≤
          h.constraintGradientLipschitz * ‖currentPoint - previousPoint‖ := by
      calc
        ‖EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint‖ =
            dist (EqualityConstrained.constraintGradient c previousPoint)
              (EqualityConstrained.constraintGradient c currentPoint) :=
          (dist_eq_norm _ _).symm
        _ ≤ h.constraintGradientLipschitz *
            dist previousPoint currentPoint :=
          h.lipschitzOn_constraintGradient.dist_le_mul previousPoint hxPrevious
            currentPoint hxCurrent
        _ = h.constraintGradientLipschitz * ‖currentPoint - previousPoint‖ := by
          rw [dist_eq_norm, norm_sub_rev]
    calc
      ‖EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint‖ ≤
          h.constraintGradientLipschitz * ‖currentPoint - previousPoint‖ :=
        hlipschitz
      _ ≤ h.constraintGradientLipschitz *
          (displacementFactor h params.delta * ‖previousStep‖) :=
        mul_le_mul_of_nonneg_left hpointDisplacement (NNReal.coe_nonneg _)
      _ = h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖previousStep‖ := by
        ring
  have hdisplacementFactorNonneg :
      0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint)
            currentMultiplier‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖previousStep‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint)
            currentMultiplier‖ ≤
          ‖EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint‖ *
              ‖currentMultiplier‖ :=
        (EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint).le_opNorm
            currentMultiplier
      _ ≤ (h.constraintGradientLipschitz * displacementFactor h params.delta *
            ‖previousStep‖) * params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplierBound (norm_nonneg _)
          (mul_nonneg
            (mul_nonneg (NNReal.coe_nonneg _) hdisplacementFactorNonneg)
            (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖previousStep‖ := by
        ring
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hcurrentPair :
      ‖-(params.beta : ℝ) • currentStep +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
            (error c currentPoint currentStep)‖ ≤
        primalConstant h params.delta params.beta params.rho * ‖currentStep‖ := by
    calc
      ‖-(params.beta : ℝ) • currentStep +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
            (error c currentPoint currentStep)‖ ≤
          ‖-(params.beta : ℝ) • currentStep‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
              (error c currentPoint currentStep)‖ := norm_add_le _ _
      _ = params.beta * ‖currentStep‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
            (error c currentPoint currentStep)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hbeta]
      _ ≤ params.beta * ‖currentStep‖ +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            params.delta * ‖currentStep‖ := add_le_add_right herrorCurrent _
      _ = primalConstant h params.delta params.beta params.rho * ‖currentStep‖ := by
        rw [primalConstant_def]
        ring
  have hpreviousPair :
      ‖(params.beta : ℝ) • previousStep -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
            (error c previousPoint previousStep)‖ ≤
        primalConstant h params.delta params.beta params.rho * ‖previousStep‖ := by
    calc
      ‖(params.beta : ℝ) • previousStep -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
            (error c previousPoint previousStep)‖ ≤
          ‖(params.beta : ℝ) • previousStep‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
              (error c previousPoint previousStep)‖ := norm_sub_le _ _
      _ = params.beta * ‖previousStep‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
            (error c previousPoint previousStep)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbeta]
      _ ≤ params.beta * ‖previousStep‖ +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            params.delta * ‖previousStep‖ := add_le_add_right herrorPrevious _
      _ = primalConstant h params.delta params.beta params.rho * ‖previousStep‖ := by
        rw [primalConstant_def]
        ring
  have hdeterministicCore :
      ‖((-(params.beta : ℝ) • currentStep +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
              (error c currentPoint currentStep)) +
          ((params.beta : ℝ) • previousStep -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
              (error c previousPoint previousStep)) +
          (gradient f previousPoint - gradient f currentPoint) +
          (EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint) currentMultiplier)‖ ≤
        primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
          primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖previousStep‖ := by
    calc
      ‖((-(params.beta : ℝ) • currentStep +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
              (error c currentPoint currentStep)) +
          ((params.beta : ℝ) • previousStep -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
              (error c previousPoint previousStep)) +
          (gradient f previousPoint - gradient f currentPoint) +
          (EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint) currentMultiplier)‖ ≤
          ‖-(params.beta : ℝ) • currentStep +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
              (error c currentPoint currentStep)‖ +
          ‖(params.beta : ℝ) • previousStep -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
              (error c previousPoint previousStep)‖ +
          ‖gradient f previousPoint - gradient f currentPoint‖ +
          ‖(EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint) currentMultiplier‖ := by
        have hfirst := norm_add_le
          (-(params.beta : ℝ) • currentStep +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
              (error c currentPoint currentStep))
          ((params.beta : ℝ) • previousStep -
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
              (error c previousPoint previousStep))
        have hsecond := norm_add_le
          ((-(params.beta : ℝ) • currentStep +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
                (error c currentPoint currentStep)) +
            ((params.beta : ℝ) • previousStep -
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
                (error c previousPoint previousStep)))
          (gradient f previousPoint - gradient f currentPoint)
        have hthird := norm_add_le
          (((-(params.beta : ℝ) • currentStep +
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
                  (error c currentPoint currentStep)) +
              ((params.beta : ℝ) • previousStep -
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
                  (error c previousPoint previousStep))) +
            (gradient f previousPoint - gradient f currentPoint))
          ((EqualityConstrained.constraintGradient c previousPoint -
            EqualityConstrained.constraintGradient c currentPoint) currentMultiplier)
        linarith
      _ ≤ primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
          primalConstant h params.delta params.beta params.rho * ‖previousStep‖ +
          h.gradientLipschitz * displacementFactor h params.delta * ‖previousStep‖ +
          h.constraintGradientLipschitz * params.multiplierBound *
            displacementFactor h params.delta * ‖previousStep‖ :=
        add_le_add (add_le_add (add_le_add hcurrentPair hpreviousPair)
          hgradientDifference) hoperatorApplied
      _ = primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
          primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖previousStep‖ := by
        rw [primalComparisonConstant_def]
        ring
  have hidentity := constraintGradientMultiplierIncrement_eq
    (f := f) c params.rho params.beta previousPoint currentPoint previousGradient
    currentGradient previousStep currentStep previousMultiplier currentMultiplier
    hpreviousMinimizes hcurrentMinimizes hmultiplier
  rw [hidentity]
  have herrorDifference :
      ‖(previousGradient - gradient f previousPoint) -
          (currentGradient - gradient f currentPoint)‖ ≤
        ‖currentGradient - gradient f currentPoint‖ +
          ‖previousGradient - gradient f previousPoint‖ := by
    calc
      ‖(previousGradient - gradient f previousPoint) -
          (currentGradient - gradient f currentPoint)‖ ≤
          ‖previousGradient - gradient f previousPoint‖ +
            ‖currentGradient - gradient f currentPoint‖ := norm_sub_le _ _
      _ = ‖currentGradient - gradient f currentPoint‖ +
          ‖previousGradient - gradient f previousPoint‖ := by
        ring
  calc
    ‖((-(params.beta : ℝ) • currentStep +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
            (error c currentPoint currentStep)) +
        ((params.beta : ℝ) • previousStep -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
            (error c previousPoint previousStep)) +
        (gradient f previousPoint - gradient f currentPoint) +
        (EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint) currentMultiplier) +
        ((previousGradient - gradient f previousPoint) -
          (currentGradient - gradient f currentPoint))‖ ≤
        ‖((-(params.beta : ℝ) • currentStep +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c currentPoint
            (error c currentPoint currentStep)) +
        ((params.beta : ℝ) • previousStep -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c previousPoint
            (error c previousPoint previousStep)) +
        (gradient f previousPoint - gradient f currentPoint) +
        (EqualityConstrained.constraintGradient c previousPoint -
          EqualityConstrained.constraintGradient c currentPoint) currentMultiplier)‖ +
          ‖(previousGradient - gradient f previousPoint) -
            (currentGradient - gradient f currentPoint)‖ := norm_add_le _ _
    _ ≤ primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
          primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖previousStep‖ +
          ‖currentGradient - gradient f currentPoint‖ +
          ‖previousGradient - gradient f previousPoint‖ :=
      by
        simpa only [add_assoc] using
          (add_le_add hdeterministicCore herrorDifference)

/-- A constraint-gradient increment bound at a
regular point yields the corrected squared multiplier estimate. -/
theorem normMultiplierIncrement_sq_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (x : EuclideanSpace ℝ (Fin n))
    (increment : EuclideanSpace ℝ (Fin m))
    (currentStep previousStep currentError previousError :
      EuclideanSpace ℝ (Fin n))
    (hx : x ∈ h.region)
    (hcomparison :
      ‖EqualityConstrained.constraintGradient c x increment‖ ≤
        primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
          primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖previousStep‖ +
          ‖currentError‖ + ‖previousError‖) :
    ‖increment‖ ^ 2 ≤
      multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖currentError‖ ^ 2 + ‖previousError‖ ^ 2) := by
  have hlicq := h.licqLowerBound x hx increment
  have hscaled := hlicq.trans hcomparison
  have herrorFactorNonneg : 0 ≤ errorFactor h params.delta := by
    rw [errorFactor_def, errorConstant_def]
    positivity
  have hdisplacementFactorNonneg : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hprimalNonneg :
      0 ≤ primalConstant h params.delta params.beta params.rho := by
    rw [primalConstant_def]
    exact add_nonneg params.spec.1.2.1.le
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg params.spec.1.2.2.1.le (NNReal.coe_nonneg _))
            herrorFactorNonneg)
        (NNReal.coe_nonneg _))
  have hcomparisonNonneg :
      0 ≤ primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [primalComparisonConstant_def]
    exact add_nonneg hprimalNonneg
      (mul_nonneg
        (add_nonneg (NNReal.coe_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))
        hdisplacementFactorNonneg)
  have hrightNonneg :
      0 ≤ primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖previousStep‖ +
        ‖currentError‖ + ‖previousError‖ := by
    positivity
  have hleftNonneg :
      0 ≤ (h.licqModulus : ℝ) * ‖increment‖ := by
    positivity
  have hscaledSquare :
      ((h.licqModulus : ℝ) * ‖increment‖) ^ 2 ≤
        (primalConstant h params.delta params.beta params.rho * ‖currentStep‖ +
          primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖previousStep‖ +
          ‖currentError‖ + ‖previousError‖) ^ 2 :=
    (sq_le_sq₀ hleftNonneg hrightNonneg).2 hscaled
  have hfour := Real.sq_weighted_four_sum_le
    (primalConstant h params.delta params.beta params.rho)
    (primalComparisonConstant h params.delta params.beta params.rho
      params.multiplierBound)
    ‖currentStep‖ ‖previousStep‖ ‖currentError‖ ‖previousError‖
  have hscaledExpanded :
      (h.licqModulus : ℝ) ^ 2 * ‖increment‖ ^ 2 ≤
        4 *
          (max (primalConstant h params.delta params.beta params.rho ^ 2)
              (primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
          (‖currentError‖ ^ 2 + ‖previousError‖ ^ 2)) := by
    calc
      (h.licqModulus : ℝ) ^ 2 * ‖increment‖ ^ 2 =
          ((h.licqModulus : ℝ) * ‖increment‖) ^ 2 := by
        ring
      _ ≤ (primalConstant h params.delta params.beta params.rho *
            ‖currentStep‖ +
          primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖previousStep‖ +
          ‖currentError‖ + ‖previousError‖) ^ 2 := hscaledSquare
      _ ≤ 4 *
          (max (primalConstant h params.delta params.beta params.rho ^ 2)
              (primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
          (‖currentError‖ ^ 2 + ‖previousError‖ ^ 2)) := hfour
  have hsigmaSq : 0 < (h.licqModulus : ℝ) ^ 2 :=
    sq_pos_of_pos h.licqModulus_pos
  have hscaledCommuted :
      ‖increment‖ ^ 2 * (h.licqModulus : ℝ) ^ 2 ≤
        4 *
          (max (primalConstant h params.delta params.beta params.rho ^ 2)
              (primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
          (‖currentError‖ ^ 2 + ‖previousError‖ ^ 2)) := by
    simpa only [mul_comm] using hscaledExpanded
  calc
    ‖increment‖ ^ 2 ≤
        (4 *
          (max (primalConstant h params.delta params.beta params.rho ^ 2)
              (primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2) *
            (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
          (‖currentError‖ ^ 2 + ‖previousError‖ ^ 2))) /
          (h.licqModulus : ℝ) ^ 2 :=
      (le_div_iff₀ hsigmaSq).2 hscaledCommuted
    _ = multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖currentStep‖ ^ 2 + ‖previousStep‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖currentError‖ ^ 2 + ‖previousError‖ ^ 2) := by
      rw [multiplierPrimalConstant_def, LALM.multiplierErrorConstant_def]
      ring

namespace StochasticRun

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+}

/-- At every positive iteration and on each sample path, subtracting consecutive
corrected stationarity identities expresses the constraint-gradient image of the multiplier
increment in terms of the two base steps, their correction errors, the gradient changes,
and the previous-minus-current estimator error. -/
lemma constraintGradientMultiplierIncrement
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (omega : Ω) :
    EqualityConstrained.constraintGradient c (run.point k omega)
        (run.multiplier (k + 1) omega - run.multiplier k omega) =
      (-(params.beta : ℝ) • run.baseStep k omega +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k omega)
            (error c (run.point k omega) (run.baseStep k omega))) +
        ((params.beta : ℝ) • run.baseStep (k - 1) omega -
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point (k - 1) omega)
            (error c (run.point (k - 1) omega) (run.baseStep (k - 1) omega))) +
        (gradient f (run.point (k - 1) omega) - gradient f (run.point k omega)) +
        (EqualityConstrained.constraintGradient c (run.point (k - 1) omega) -
          EqualityConstrained.constraintGradient c (run.point k omega))
            (run.multiplier k omega) +
        (run.gradientError (k - 1) omega - run.gradientError k omega) := by
  have hcurrentMinimizes :
      IsMinOn (LALM.stepModelWithGradient c (run.gradientEstimate k omega)
        params.rho params.beta (run.point k omega) (run.multiplier k omega))
          Set.univ (run.baseStep k omega) := by
    simpa only [run.gradientEstimate_apply] using run.minimizes_baseStep k omega
  have hpreviousMinimizes :
      IsMinOn (LALM.stepModelWithGradient c (run.gradientEstimate (k - 1) omega)
        params.rho params.beta (run.point (k - 1) omega)
          (run.multiplier (k - 1) omega)) Set.univ (run.baseStep (k - 1) omega) := by
    simpa only [run.gradientEstimate_apply] using run.minimizes_baseStep (k - 1) omega
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hpreviousMultiplier : run.multiplier k omega =
      nextMultiplier c params.rho (run.point (k - 1) omega)
        (run.multiplier (k - 1) omega) (run.baseStep (k - 1) omega) := by
    simpa only [hpred] using run.multiplier_succ (k - 1) omega

  simpa only [← run.multiplier_succ k omega, ← run.gradientError_apply] using
    (constraintGradientMultiplierIncrement_eq (f := f) c params.rho params.beta
      (run.point (k - 1) omega) (run.point k omega)
      (run.gradientEstimate (k - 1) omega) (run.gradientEstimate k omega)
      (run.baseStep (k - 1) omega) (run.baseStep k omega)
      (run.multiplier (k - 1) omega) (run.multiplier k omega)
      hpreviousMinimizes hcurrentMinimizes hpreviousMultiplier)

/-- When two consecutive corrected base steps are admissible and within the radius
and the current multiplier is bounded, its constraint-gradient increment is bounded by
weighted step norms and the sum of the two estimator-error norms. -/
lemma normConstraintGradientMultiplierIncrement_le_of_bounds
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (omega : Ω)
    (hadmCurrent : IsAdmissible h (run.point k omega) (run.baseStep k omega))
    (hadmPrevious : IsAdmissible h (run.point (k - 1) omega)
      (run.baseStep (k - 1) omega))
    (hstepCurrent : ‖run.baseStep k omega‖ ≤ params.delta)
    (hstepPrevious : ‖run.baseStep (k - 1) omega‖ ≤ params.delta)
    (hmultiplier : ‖run.multiplier k omega‖ ≤ params.multiplierBound) :
    ‖EqualityConstrained.constraintGradient c (run.point k omega)
        (run.multiplier (k + 1) omega - run.multiplier k omega)‖ ≤
      primalConstant h params.delta params.beta params.rho * ‖run.baseStep k omega‖ +
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.baseStep (k - 1) omega‖ +
        ‖run.gradientError k omega‖ + ‖run.gradientError (k - 1) omega‖ := by
  have hcurrentMinimizes :
      IsMinOn (LALM.stepModelWithGradient c (run.gradientEstimate k omega)
        params.rho params.beta (run.point k omega) (run.multiplier k omega))
          Set.univ (run.baseStep k omega) := by
    simpa only [run.gradientEstimate_apply] using run.minimizes_baseStep k omega
  have hpreviousMinimizes :
      IsMinOn (LALM.stepModelWithGradient c (run.gradientEstimate (k - 1) omega)
        params.rho params.beta (run.point (k - 1) omega)
          (run.multiplier (k - 1) omega)) Set.univ (run.baseStep (k - 1) omega) := by
    simpa only [run.gradientEstimate_apply] using run.minimizes_baseStep (k - 1) omega
  have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hpreviousMultiplier : run.multiplier k omega =
      nextMultiplier c params.rho (run.point (k - 1) omega)
        (run.multiplier (k - 1) omega) (run.baseStep (k - 1) omega) := by
    simpa only [hpred] using run.multiplier_succ (k - 1) omega

  have hpreviousPoint : run.point k omega =
      nextPoint c (run.point (k - 1) omega) (run.baseStep (k - 1) omega) := by
    simpa only [hpred] using run.point_succ (k - 1) omega
  simpa only [← run.multiplier_succ k omega, ← run.gradientError_apply] using
    (normConstraintGradientMultiplierIncrement_le_of_transitions h params
      (run.point (k - 1) omega) (run.point k omega)
      (run.multiplier (k - 1) omega) (run.multiplier k omega)
      (run.gradientEstimate (k - 1) omega) (run.gradientEstimate k omega)
      (run.baseStep (k - 1) omega) (run.baseStep k omega)
      hpreviousMinimizes hcurrentMinimizes hpreviousPoint hpreviousMultiplier
      hadmPrevious hadmCurrent hstepPrevious hstepCurrent hmultiplier)

/-- At a positive iteration within an admissible prefix, the constraint-gradient
image of the corrected multiplier increment is bounded pathwise by the weighted adjacent
step norms and the two estimator-error norms. -/
lemma normConstraintGradientMultiplierIncrement_le
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) (omega : Ω) :
    ‖EqualityConstrained.constraintGradient c (run.point k omega)
        (run.multiplier (k + 1) omega - run.multiplier k omega)‖ ≤
      primalConstant h params.delta params.beta params.rho * ‖run.baseStep k omega‖ +
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.baseStep (k - 1) omega‖ +
        ‖run.gradientError k omega‖ + ‖run.gradientError (k - 1) omega‖ := by
  -- Project the two adjacent transitions and their norm bounds at this sample path.
  have hkPrevious : k - 1 < N := by omega
  have hkLeN : k ≤ N := by omega
  have hadmissible := (run.isAdmissiblePrefix_iff N).1 h_admissible
  have hbounds := run.admissiblePrefix_normBounds N h_admissible
  exact run.normConstraintGradientMultiplierIncrement_le_of_bounds k hk_pos omega
    (hadmissible k hk omega) (hadmissible (k - 1) hkPrevious omega)
    (hbounds.1 k hk omega) (hbounds.1 (k - 1) hkPrevious omega)
    (hbounds.2 k hkLeN omega)

/-- When two consecutive corrected base steps are admissible and within the radius
and the current multiplier is bounded, the squared multiplier increment is bounded by
weighted sums of the adjacent squared step norms and squared estimator-error norms. -/
theorem norm_multiplier_succ_sub_sq_le_of_bounds
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (omega : Ω)
    (hadmCurrent : IsAdmissible h (run.point k omega) (run.baseStep k omega))
    (hadmPrevious : IsAdmissible h (run.point (k - 1) omega)
      (run.baseStep (k - 1) omega))
    (hstepCurrent : ‖run.baseStep k omega‖ ≤ params.delta)
    (hstepPrevious : ‖run.baseStep (k - 1) omega‖ ≤ params.delta)
    (hmultiplier : ‖run.multiplier k omega‖ ≤ params.multiplierBound) :
    ‖run.multiplier (k + 1) omega - run.multiplier k omega‖ ^ 2 ≤
      multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.baseStep k omega‖ ^ 2 + ‖run.baseStep (k - 1) omega‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖run.gradientError k omega‖ ^ 2 +
          ‖run.gradientError (k - 1) omega‖ ^ 2) := by
  exact normMultiplierIncrement_sq_le h params (run.point k omega)
    (run.multiplier (k + 1) omega - run.multiplier k omega)
    (run.baseStep k omega) (run.baseStep (k - 1) omega)
    (run.gradientError k omega) (run.gradientError (k - 1) omega)
    (base_mem_region h (run.point k omega) (run.baseStep k omega) hadmCurrent)
    (run.normConstraintGradientMultiplierIncrement_le_of_bounds
      k hk_pos omega hadmCurrent hadmPrevious hstepCurrent hstepPrevious hmultiplier)

/-- At a positive iteration within an admissible prefix, the squared corrected
multiplier increment is bounded pathwise by weighted sums of the adjacent squared step norms
and squared estimator-error norms. -/
theorem norm_multiplier_succ_sub_sq_le
    (run : StochasticRun h oracle P x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) (omega : Ω) :
    ‖run.multiplier (k + 1) omega - run.multiplier k omega‖ ^ 2 ≤
      multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.baseStep k omega‖ ^ 2 + ‖run.baseStep (k - 1) omega‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖run.gradientError k omega‖ ^ 2 +
          ‖run.gradientError (k - 1) omega‖ ^ 2) := by
  -- Project the two adjacent transitions and their norm bounds at this sample path.
  have hkPrevious : k - 1 < N := by omega
  have hkLeN : k ≤ N := by omega
  have hadmissible := (run.isAdmissiblePrefix_iff N).1 h_admissible
  have hbounds := run.admissiblePrefix_normBounds N h_admissible
  exact run.norm_multiplier_succ_sub_sq_le_of_bounds k hk_pos omega
    (hadmissible k hk omega) (hadmissible (k - 1) hkPrevious omega)
    (hbounds.1 k hk omega) (hbounds.1 (k - 1) hkPrevious omega)
    (hbounds.2 k hkLeN omega)

end StochasticRun

end LALM.Correction

end
