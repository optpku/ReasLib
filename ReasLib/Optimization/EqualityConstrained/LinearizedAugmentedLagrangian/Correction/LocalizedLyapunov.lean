/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.LocalizedTransition
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPathEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lyapunov descent for localized corrected transitions

An active canonical transition uses the clipped gradient estimate from the fresh
batch. At a fixed multiplier, the augmented Lagrangian decreases by a multiple
of the squared base step up to a term proportional to the squared estimation
error.

For two compatible active transitions, the squared multiplier increment is
controlled by their squared steps and squared estimation errors. Combining the
estimates gives corrected Lyapunov descent at positive indices, with an error
term from the two adjacent batches.
-/

public section

open MeasureTheory
open scoped LALM NNReal

namespace LALM.Correction.StochasticRun.Localization

universe u

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {Q B b : ℕ+} {confidence : ℝ}

/-- The clipped estimate error attached to a finite
active state and its fresh batch. -/
@[expose] noncomputable def canonicalActiveGradientErrorAt
    (h : EqualityConstrained.Regularity f c)
    (oracle : EqualityConstrained.StochasticOracle f h.region ν)
    (params : Parameters h x₀ multiplier₀) (Q B b : ℕ+)
    {X : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ)
    (z : ActivePreBatchState h params X × (ℕ → Ξ)) :
    EuclideanSpace ℝ (Fin n) :=
  canonicalClippedEstimateAt h oracle Q B b k (activeNumericalInput z) -
    gradient f z.1.1.1

/-- Every finite active canonical transition satisfies the
fixed-multiplier augmented-Lagrangian descent inequality. -/
theorem canonicalActiveAugmentedLagrangianDescent
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ) (z : ActivePreBatchState h params X × (ℕ → Ξ)) :
    ℒ[f, c; params.rho](canonicalActiveNextPointAt h oracle params Q B b k z,
        z.1.1.2.2.1) ≤
      ℒ[f, c; params.rho](z.1.1.1, z.1.1.2.2.1) -
        (params.beta / 2) *
          ‖canonicalActiveBaseStepAt h oracle params Q B b k z‖ ^ 2 +
        (2 / params.beta) *
          ‖canonicalActiveGradientErrorAt h oracle params Q B b k z‖ ^ 2 := by
  rcases z with ⟨s, batch⟩
  have hminimizesCanonical :=
    LALM.Run.modelStep_minimizes c params.rho params.beta
      s.1.1
      (canonicalClippedEstimateAt h oracle Q B b k
        (activeNumericalInput (s, batch)))
      s.1.2.2.1 params.spec.1.2.2.1 params.spec.1.2.1
  have hminimizes : IsMinOn
      (LALM.stepModelWithGradient c
        (canonicalClippedEstimateAt h oracle Q B b k
          (activeNumericalInput (s, batch)))
        params.rho params.beta s.1.1 s.1.2.2.1) Set.univ
      (canonicalActiveBaseStepAt h oracle params Q B b k (s, batch)) := by
    simpa only [canonicalActiveBaseStepAt_apply, canonicalClippedEstimateAt,
      activeNumericalInput] using hminimizesCanonical
  have hdescent := augmentedLagrangianDescent_of_transitionBounds h params
    s.1.1 s.1.2.2.1
    (canonicalClippedEstimateAt h oracle Q B b k
      (activeNumericalInput (s, batch)))
    (canonicalActiveBaseStepAt h oracle params Q B b k (s, batch)) hminimizes
    (canonicalActiveBaseStepAt_isAdmissible h_region k (s, batch))
    (norm_canonicalActiveBaseStepAt_le h_region k (s, batch))
    s.norm_effectiveMultiplier_le
  simpa only [canonicalActiveNextPointAt_apply, canonicalActiveGradientErrorAt] using
    hdescent

/-- Two compatible finite active canonical transitions satisfy
the corrected squared multiplier-increment estimate. -/
theorem canonicalActiveMultiplierIncrementSquare_le
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ)
    (previous : ActivePreBatchState h params X × (ℕ → Ξ))
    (current : ActivePreBatchState h params X × (ℕ → Ξ))
    (hcurrentData : current.1.1 =
      canonicalActiveNextDataAt h oracle params Q B b k previous) :
    ‖canonicalActiveNextMultiplierAt h oracle params Q B b (k + 1) current -
        current.1.1.2.2.1‖ ^ 2 ≤
      multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) current‖ ^ 2 +
          ‖canonicalActiveBaseStepAt h oracle params Q B b k previous‖ ^ 2) +
      LALM.multiplierErrorConstant h *
        (‖canonicalActiveGradientErrorAt h oracle params Q B b (k + 1) current‖ ^ 2 +
          ‖canonicalActiveGradientErrorAt h oracle params Q B b k previous‖ ^ 2) := by
  rcases previous with ⟨sPrevious, batchPrevious⟩
  rcases current with ⟨sCurrent, batchCurrent⟩
  have hpreviousPoint :
      sCurrent.1.1 = nextPoint c sPrevious.1.1
        (canonicalActiveBaseStepAt h oracle params Q B b k (sPrevious, batchPrevious)) := by
    rw [hcurrentData, canonicalActiveNextDataAt_current, canonicalActiveNextPointAt_apply]
  have hcurrentMultiplier :
      sCurrent.1.2.2.1 = nextMultiplier c params.rho sPrevious.1.1 sPrevious.1.2.2.1
        (canonicalActiveBaseStepAt h oracle params Q B b k (sPrevious, batchPrevious)) := by
    rw [hcurrentData, canonicalActiveNextDataAt_multiplier, canonicalActiveNextMultiplierAt_apply]
  have hpreviousMinimizes :=
    LALM.Run.modelStep_minimizes c params.rho params.beta
      sPrevious.1.1
      (canonicalClippedEstimateAt h oracle Q B b k
        (activeNumericalInput (sPrevious, batchPrevious)))
      sPrevious.1.2.2.1 params.spec.1.2.2.1 params.spec.1.2.1
  have hcurrentMinimizes :=
    LALM.Run.modelStep_minimizes c params.rho params.beta
      sCurrent.1.1
      (canonicalClippedEstimateAt h oracle Q B b (k + 1)
        (activeNumericalInput (sCurrent, batchCurrent)))
      sCurrent.1.2.2.1 params.spec.1.2.2.1 params.spec.1.2.1
  have hpreviousMinimizes' : IsMinOn
      (LALM.stepModelWithGradient c
        (canonicalClippedEstimateAt h oracle Q B b k
          (activeNumericalInput (sPrevious, batchPrevious)))
        params.rho params.beta sPrevious.1.1 sPrevious.1.2.2.1) Set.univ
      (canonicalActiveBaseStepAt h oracle params Q B b k
        (sPrevious, batchPrevious)) := by
    simpa only [canonicalActiveBaseStepAt_apply, canonicalClippedEstimateAt,
      activeNumericalInput] using hpreviousMinimizes
  have hcurrentMinimizes' : IsMinOn
      (LALM.stepModelWithGradient c
        (canonicalClippedEstimateAt h oracle Q B b (k + 1)
          (activeNumericalInput (sCurrent, batchCurrent)))
        params.rho params.beta sCurrent.1.1 sCurrent.1.2.2.1) Set.univ
      (canonicalActiveBaseStepAt h oracle params Q B b (k + 1)
        (sCurrent, batchCurrent)) := by
    simpa only [canonicalActiveBaseStepAt_apply, canonicalClippedEstimateAt,
      activeNumericalInput] using hcurrentMinimizes
  have hcomparison := normConstraintGradientMultiplierIncrement_le_of_transitions
    (f := f) (c := c) h params sPrevious.1.1 sCurrent.1.1
    sPrevious.1.2.2.1 sCurrent.1.2.2.1
    (canonicalClippedEstimateAt h oracle Q B b k
      (activeNumericalInput (sPrevious, batchPrevious)))
    (canonicalClippedEstimateAt h oracle Q B b (k + 1)
      (activeNumericalInput (sCurrent, batchCurrent)))
    (canonicalActiveBaseStepAt h oracle params Q B b k
      (sPrevious, batchPrevious))
    (canonicalActiveBaseStepAt h oracle params Q B b (k + 1)
      (sCurrent, batchCurrent))
    hpreviousMinimizes' hcurrentMinimizes'
    hpreviousPoint hcurrentMultiplier
    (canonicalActiveBaseStepAt_isAdmissible h_region k (sPrevious, batchPrevious))
    (canonicalActiveBaseStepAt_isAdmissible h_region (k + 1)
      (sCurrent, batchCurrent))
    (norm_canonicalActiveBaseStepAt_le h_region k (sPrevious, batchPrevious))
    (norm_canonicalActiveBaseStepAt_le h_region (k + 1) (sCurrent, batchCurrent))
    sCurrent.norm_multiplier_le
  have hcomparison' :
      ‖EqualityConstrained.constraintGradient c sCurrent.1.1
          (canonicalActiveNextMultiplierAt h oracle params Q B b (k + 1)
            (sCurrent, batchCurrent) - sCurrent.1.2.2.1)‖ ≤
        primalConstant h params.delta params.beta params.rho *
            ‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1)
              (sCurrent, batchCurrent)‖ +
          primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound *
            ‖canonicalActiveBaseStepAt h oracle params Q B b k
              (sPrevious, batchPrevious)‖ +
          ‖canonicalActiveGradientErrorAt h oracle params Q B b (k + 1)
              (sCurrent, batchCurrent)‖ +
          ‖canonicalActiveGradientErrorAt h oracle params Q B b k
              (sPrevious, batchPrevious)‖ := by
    simpa only [canonicalActiveNextMultiplierAt_apply,
      canonicalActiveGradientErrorAt] using hcomparison
  have hsq := normMultiplierIncrement_sq_le
    (f := f) (c := c) h params sCurrent.1.1
    (canonicalActiveNextMultiplierAt h oracle params Q B b (k + 1)
      (sCurrent, batchCurrent) - sCurrent.1.2.2.1)
    (canonicalActiveBaseStepAt h oracle params Q B b (k + 1)
      (sCurrent, batchCurrent))
    (canonicalActiveBaseStepAt h oracle params Q B b k (sPrevious, batchPrevious))
    (canonicalActiveGradientErrorAt h oracle params Q B b (k + 1)
      (sCurrent, batchCurrent))
    (canonicalActiveGradientErrorAt h oracle params Q B b k
      (sPrevious, batchPrevious))
    (canonicalActivePoint_mem_region h_region (sCurrent, batchCurrent))
    hcomparison'
  simpa only [canonicalActiveGradientErrorAt] using hsq

/-- A positive-index finite active transition decreases the
corrected Lyapunov value up to the two adjacent clipped-estimate errors. -/
theorem canonicalActiveFiniteLyapunovDescent
    (h_region : RegionCondition h oracle params confidence X)
    (k : ℕ)
    (previous : ActivePreBatchState h params X × (ℕ → Ξ))
    (current : ActivePreBatchState h params X × (ℕ → Ξ))
    (hcurrentData : current.1.1 =
      canonicalActiveNextDataAt h oracle params Q B b k previous) :
    finiteActiveLyapunov h params
        (canonicalActiveNextPointAt h oracle params Q B b (k + 1) current)
        (canonicalActiveNextMultiplierAt h oracle params Q B b (k + 1) current)
        (canonicalActiveBaseStepAt h oracle params Q B b (k + 1) current) ≤
      finiteActiveLyapunov h params current.1.1.1 current.1.1.2.2.1
        (canonicalActiveBaseStepAt h oracle params Q B b k previous) -
        (params.beta / 4) *
          ‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) current‖ ^ 2 +
        lyapunovErrorConstant h params *
          (‖canonicalActiveGradientErrorAt h oracle params Q B b (k + 1) current‖ ^ 2 +
            ‖canonicalActiveGradientErrorAt h oracle params Q B b k previous‖ ^ 2) := by
  rcases current with ⟨s, batch⟩
  have hlagrangian := canonicalActiveAugmentedLagrangianDescent
    (h := h) (oracle := oracle) (params := params) (Q := Q) (B := B) (b := b)
    h_region (k + 1) (s, batch)
  have hmultiplier := canonicalActiveMultiplierIncrementSquare_le
    (h := h) (oracle := oracle) (params := params) (Q := Q) (B := B) (b := b)
    h_region k previous (s, batch) hcurrentData
  rw [canonicalActiveNextPointAt_apply] at hlagrangian
  have hmultiplierDivided :=
    (div_le_div_iff_of_pos_right params.spec.1.2.2.1).2 hmultiplier
  have hmultiplierDiv :
      ‖canonicalActiveNextMultiplierAt h oracle params Q B b (k + 1) (s, batch) -
          (s, batch).1.1.2.2.1‖ ^ 2 / params.rho ≤
        (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) *
          (‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 +
            ‖canonicalActiveBaseStepAt h oracle params Q B b k previous‖ ^ 2) +
        (LALM.multiplierErrorConstant h / params.rho) *
          (‖canonicalActiveGradientErrorAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 +
            ‖canonicalActiveGradientErrorAt h oracle params Q B b k previous‖ ^ 2) := by
    calc
      ‖canonicalActiveNextMultiplierAt h oracle params Q B b (k + 1) (s, batch) -
          (s, batch).1.1.2.2.1‖ ^ 2 / params.rho ≤
          (multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound *
                (‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 +
                  ‖canonicalActiveBaseStepAt h oracle params Q B b k previous‖ ^ 2) +
            LALM.multiplierErrorConstant h *
              (‖canonicalActiveGradientErrorAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 +
                ‖canonicalActiveGradientErrorAt h oracle params Q B b k previous‖ ^ 2)) /
            params.rho := hmultiplierDivided
      _ = (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) *
          (‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 +
            ‖canonicalActiveBaseStepAt h oracle params Q B b k previous‖ ^ 2) +
          (LALM.multiplierErrorConstant h / params.rho) *
            (‖canonicalActiveGradientErrorAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 +
              ‖canonicalActiveGradientErrorAt h oracle params Q B b k previous‖ ^ 2) := by
        ring
  have hcoefficient :=
    StochasticRun.BoundedAdmissiblePath.multiplierPrimalConstant_div_rho_le_beta_div_eight
      h params
  rw [canonicalActiveNextMultiplierAt_apply] at hmultiplierDiv
  have htwiceCoefficient :
      2 * (multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound / params.rho) ≤ params.beta / 4 := by
    linarith
  have hcurrentCoefficient :
      2 * (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
          ‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 ≤
        (params.beta / 4) *
          ‖canonicalActiveBaseStepAt h oracle params Q B b (k + 1) (s, batch)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right htwiceCoefficient (sq_nonneg _)
  have hpreviousErrorNonneg :
      (0 : ℝ) ≤ (2 / params.beta) *
        ‖canonicalActiveGradientErrorAt h oracle params Q B b k previous‖ ^ 2 := by
    positivity
  rw [finiteActiveLyapunov_def, finiteActiveLyapunov_def]
  rw [canonicalActiveNextPointAt_apply, canonicalActiveNextMultiplierAt_apply]
  rw [augmentedLagrangian_nextMultiplier_eq]
  rw [lyapunovErrorConstant_def]
  have hsum := add_le_add hlagrangian hmultiplierDiv
  linarith [hsum, hcurrentCoefficient, hpreviousErrorNonneg]

end LALM.Correction.StochasticRun.Localization

end
