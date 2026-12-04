/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.DeterministicLocalization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.DeterministicResidual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPathEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.LiftedState
public import ReasLib.Analysis.KurdykaLojasiewicz.Gradient
import all ReasLib.Optimization.EqualityConstrained.KKT
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the deterministic corrected method

Descent of the lifted energy and a bound on its gradient in terms of two
consecutive base steps give finite length for a localized corrected
linearized augmented Lagrangian run. The proof uses compactness of the
corrected sublevel and the gradient Kurdyka–Łojasiewicz property at all
lifted cluster points.

A bound on the correction transfers summability of the base steps to
summability of the actual primal displacements. The primal and multiplier
iterates converge jointly to a Karush–Kuhn–Tucker pair.
-/

public section

open Filter Topology
open scoped BigOperators InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace Run

/-- A corrected multiplier update increases the
augmented Lagrangian by its squared increment divided by the penalty. -/
private lemma augmentedLagrangian_multiplier_succ_eq
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) :
    ℒ[f, c; params.rho](run.point (k + 1), run.multiplier (k + 1)) =
      ℒ[f, c; params.rho](run.point (k + 1), run.multiplier k) +
        ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho := by
  simpa only [← run.point_succ k, ← run.multiplier_succ k] using
    augmentedLagrangian_nextMultiplier_eq h params (run.point k) (run.multiplier k)
      (run.baseStep k)

/-- The corrected lifted energy controls the square
of the natural two-base-step trajectory length. -/
private lemma liftedEnergyDescent
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hk : 1 ≤ k) :
    (params.beta / 16) *
        (‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖) ^ 2 ≤
      LALM.liftedEnergy f c params.rho params.beta (run.liftedIterate k) -
        LALM.liftedEnergy f c params.rho params.beta
          (run.liftedIterate (k + 1)) := by
  -- Corrected primal descent and the adjacent-step multiplier estimate give
  -- the lifted sufficient-decrease inequality.
  have hAdmissible := allPrefixesAdmissible h params h_region run (k + 1)
  have hLagrangian :=
    run.augmentedLagrangian_point_succ_le h params hAdmissible (Nat.lt_succ_self k)
  have hMultiplier :=
    run.norm_multiplier_succ_sub_sq_le h params hAdmissible hk
      (Nat.lt_succ_self k)
  have hMultiplierDiv :
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho ≤
        (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
            (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
    have hDivided := (div_le_div_iff_of_pos_right run.rho_pos).2 hMultiplier
    calc
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho ≤
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound *
              (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2)) /
                params.rho := hDivided
      _ = (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho) *
              (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by ring
  have hCoefficient := StochasticRun.BoundedAdmissiblePath.multiplierPrimalConstant_div_rho_le_beta_div_eight h params
  have hCorrection :
      (multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
            (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) ≤
        (params.beta / 8) *
            (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hCoefficient
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hTwoStepSquare :
      (‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖) ^ 2 ≤
        2 * (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖run.baseStep k‖ - ‖run.baseStep (k - 1)‖)]
  -- Expand the two lifted energies once and combine the correction terms.
  rw [run.liftedIterate_apply, run.liftedIterate_apply,
    liftedEnergy_liftedState, liftedEnergy_liftedState, Nat.add_sub_cancel,
    augmentedLagrangian_multiplier_succ_eq h params run]
  nlinarith [run.beta_pos]

/-- All corrected lifted iterates lie in one compact
subset of the lifted finite-dimensional state space. -/
private lemma existsCompactLiftedIterateRange
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (deterministicSublevel h params)) :
    ∃ K : Set (LiftedState n m), IsCompact K ∧
      K ⊆ liftedRegularityRegion h ∧ ∀ k, run.liftedIterate k ∈ K := by
  let source : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n)) :=
    (deterministicSublevel h params ×ˢ
      Metric.closedBall 0 params.multiplierBound) ×ˢ
        Metric.closedBall 0 params.delta
  let assemble :
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n)) → LiftedState n m :=
    fun z ↦ liftedState z.1.1 z.1.2 z.2
  have hSource : IsCompact source := by
    -- Compactness of the primal sublevel and Euclidean closed balls gives the
    -- compact source set for the lifted-state assembly map.
    exact (h_compact.prod (isCompact_closedBall 0 params.multiplierBound)).prod
      (isCompact_closedBall 0 params.delta)
  have hAssemble : Continuous assemble := by
    unfold assemble liftedState
    fun_prop
  refine ⟨assemble '' source, hSource.image hAssemble, ?_, fun k ↦ ?_⟩
  · rintro u ⟨z, hz, rfl⟩
    change z.1.1 ∈ h.region
    apply (deterministicRegionCondition_iff h params).1 h_region
    exact Metric.self_subset_cthickening (deterministicSublevel h params) hz.1.1
  have hPrefix := allPrefixesAdmissible h params h_region run (k + 1)
  have hkLe : k ≤ k + 1 := Nat.le_succ k
  have hkBaseStep : k - 1 < k + 1 := by omega
  have hPoint : run.point k ∈ deterministicSublevel h params :=
    (mem_deterministicSublevel h params (run.point k)).2
      ⟨objective_le_deterministicBound_of_prefix h params run hPrefix hkLe,
        constraintNorm_le_localizationBound_of_prefix h params run hPrefix hkLe⟩
  have hMultiplier : ‖run.multiplier k‖ ≤ params.multiplierBound :=
    run.norm_multiplier_le h params hPrefix hkLe
  have hBaseStep : ‖run.baseStep (k - 1)‖ ≤ params.delta :=
    run.norm_baseStep_le h params hPrefix hkBaseStep
  -- Package the three global corrected bounds as one image witness.
  rw [run.liftedIterate_apply]
  refine ⟨((run.point k, run.multiplier k), run.baseStep (k - 1)), ?_, rfl⟩
  change ((run.point k ∈ deterministicSublevel h params ∧
      run.multiplier k ∈ Metric.closedBall 0 params.multiplierBound) ∧
        run.baseStep (k - 1) ∈ Metric.closedBall 0 params.delta)
  refine ⟨⟨hPoint, ?_⟩, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMultiplier
  · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hBaseStep

/-- The corrected lifted gradient at iterate `k + 1`
is bounded by a fixed multiple of the adjacent base-step length at `k`. -/
private lemma norm_gradient_liftedEnergy_liftedIterate_succ_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, 1 ≤ k →
      ‖gradient (LALM.liftedEnergy f c params.rho params.beta)
        (run.liftedIterate (k + 1))‖ ≤
          B * (‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖) := by
  let residualCoefficient := Residual.comparisonConstant
    (primalComparisonConstant h params.delta params.beta params.rho
      params.multiplierBound)
    (multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound) params.rho
  let comparison := residualCoefficient + 1
  let B := (2 + (params.rho : ℝ) * h.constraintGradientBound) * comparison +
    (params.beta : ℝ) / 2
  have hResidualCoefficient : 0 ≤ residualCoefficient := by
    dsimp only [residualCoefficient]
    rw [Residual.comparisonConstant_def, multiplierPrimalConstant_def]
    positivity
  have hComparisonNonneg : 0 ≤ comparison := by
    dsimp only [comparison]
    linarith
  have hComparisonPos : 0 < comparison := by
    dsimp only [comparison]
    linarith
  have hComparisonSquare : residualCoefficient ≤ comparison ^ 2 := by
    dsimp only [comparison]
    nlinarith [sq_nonneg residualCoefficient]
  have hBPos : 0 < B := by
    dsimp only [B]
    positivity
  refine ⟨B, hBPos, fun k hk ↦ ?_⟩
  let twoStep := ‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖
  have hTwoStepNonneg : 0 ≤ twoStep := by
    dsimp only [twoStep]
    positivity
  have hTwoStepSquare :
      ‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2 ≤ twoStep ^ 2 := by
    dsimp only [twoStep]
    nlinarith [mul_nonneg (norm_nonneg (run.baseStep k))
      (norm_nonneg (run.baseStep (k - 1)))]
  have hAdmissible := allPrefixesAdmissible h params h_region run (k + 1)
  have hResidualSquare :=
    residual_sq_le h params run hAdmissible hk (Nat.lt_succ_self k)
  have hResidualComponents :
      ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1))‖ ^ 2 +
          ‖c (run.point (k + 1))‖ ^ 2 ≤
        residualCoefficient *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
    rw [KKT.residual_def, Real.sq_sqrt
      (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hResidualSquare
    simpa only [residualCoefficient] using hResidualSquare
  have hStationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1))‖ ^ 2 ≤
        (comparison * twoStep) ^ 2 := by
    calc
      _ ≤ residualCoefficient *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans hResidualComponents
      _ ≤ residualCoefficient * twoStep ^ 2 :=
        mul_le_mul_of_nonneg_left hTwoStepSquare hResidualCoefficient
      _ ≤ comparison ^ 2 * twoStep ^ 2 :=
        mul_le_mul_of_nonneg_right hComparisonSquare (sq_nonneg _)
      _ = (comparison * twoStep) ^ 2 := by ring
  have hConstraintSquare :
      ‖c (run.point (k + 1))‖ ^ 2 ≤ (comparison * twoStep) ^ 2 := by
    calc
      _ ≤ ‖KKT.stationarity f c (run.point (k + 1))
            (run.multiplier (k + 1))‖ ^ 2 + ‖c (run.point (k + 1))‖ ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ residualCoefficient *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) :=
        hResidualComponents
      _ ≤ residualCoefficient * twoStep ^ 2 :=
        mul_le_mul_of_nonneg_left hTwoStepSquare hResidualCoefficient
      _ ≤ comparison ^ 2 * twoStep ^ 2 :=
        mul_le_mul_of_nonneg_right hComparisonSquare (sq_nonneg _)
      _ = (comparison * twoStep) ^ 2 := by ring
  have hStationarity :
      ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1))‖ ≤ comparison * twoStep :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hComparisonNonneg hTwoStepNonneg)).1 hStationaritySquare
  have hConstraint :
      ‖c (run.point (k + 1))‖ ≤ comparison * twoStep :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hComparisonNonneg hTwoStepNonneg)).1 hConstraintSquare
  have hTransition := (run.isAdmissiblePrefix_iff h (k + 1)).1 hAdmissible k
    (Nat.lt_succ_self k)
  have hPointMem : run.point (k + 1) ∈ h.region := by
    rw [run.point_succ]
    exact nextPoint_mem_region h (run.point k) (run.baseStep k) hTransition
  have hOperator := h.norm_constraintGradient_le (run.point (k + 1)) hPointMem
  have hCorrection :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1))
          ((params.rho : ℝ) • c (run.point (k + 1)))‖ ≤
        (params.rho : ℝ) * h.constraintGradientBound * comparison * twoStep := by
    calc
      _ ≤ ‖EqualityConstrained.constraintGradient c (run.point (k + 1))‖ *
          ‖(params.rho : ℝ) • c (run.point (k + 1))‖ :=
        (EqualityConstrained.constraintGradient c
          (run.point (k + 1))).le_opNorm _
      _ = ‖EqualityConstrained.constraintGradient c (run.point (k + 1))‖ *
          ((params.rho : ℝ) * ‖c (run.point (k + 1))‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
      _ ≤ h.constraintGradientBound *
          ((params.rho : ℝ) * ‖c (run.point (k + 1))‖) :=
        mul_le_mul_of_nonneg_right hOperator
          (mul_nonneg run.rho_pos.le (norm_nonneg _))
      _ ≤ h.constraintGradientBound *
          ((params.rho : ℝ) * (comparison * twoStep)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hConstraint run.rho_pos.le)
          (NNReal.coe_nonneg h.constraintGradientBound)
      _ = (params.rho : ℝ) * h.constraintGradientBound * comparison *
          twoStep := by ring
  have hShiftedStationarity :
      ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1) +
            (params.rho : ℝ) • c (run.point (k + 1)))‖ ≤
        (1 + (params.rho : ℝ) * h.constraintGradientBound) * comparison *
          twoStep := by
    have hIdentity :
        KKT.stationarity f c (run.point (k + 1))
            (run.multiplier (k + 1) +
              (params.rho : ℝ) • c (run.point (k + 1))) =
          KKT.stationarity f c (run.point (k + 1))
              (run.multiplier (k + 1)) +
            EqualityConstrained.constraintGradient c (run.point (k + 1))
              ((params.rho : ℝ) • c (run.point (k + 1))) := by
      simp only [KKT.stationarity_def, map_add]
      abel
    rw [hIdentity]
    calc
      _ ≤ ‖KKT.stationarity f c (run.point (k + 1))
              (run.multiplier (k + 1))‖ +
            ‖EqualityConstrained.constraintGradient c (run.point (k + 1))
              ((params.rho : ℝ) • c (run.point (k + 1)))‖ := norm_add_le _ _
      _ ≤ comparison * twoStep +
            (params.rho : ℝ) * h.constraintGradientBound * comparison * twoStep :=
        add_le_add hStationarity hCorrection
      _ = (1 + (params.rho : ℝ) * h.constraintGradientBound) * comparison *
          twoStep := by ring
  have hGradient :
      gradient (LALM.liftedEnergy f c params.rho params.beta)
          (run.liftedIterate (k + 1)) =
        liftedState
          (KKT.stationarity f c (run.point (k + 1))
            (run.multiplier (k + 1) +
              (params.rho : ℝ) • c (run.point (k + 1))))
          (c (run.point (k + 1)))
          ((params.beta / 2 : ℝ) • run.baseStep k) := by
    rw [run.liftedIterate_apply, Nat.add_sub_cancel]
    exact (hasGradientAt_liftedEnergy_liftedState h params.rho params.beta
      (run.point (k + 1)) (run.baseStep k)
      (run.multiplier (k + 1)) hPointMem).gradient
  have hStepPart :
      ‖(params.beta / 2 : ℝ) • run.baseStep k‖ ≤
        ((params.beta : ℝ) / 2) * twoStep := by
    have hTwoPos : (0 : ℝ) < 2 := by norm_num
    have hBetaHalfPos : 0 < (params.beta : ℝ) / 2 :=
      div_pos run.beta_pos hTwoPos
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos hBetaHalfPos]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg (run.baseStep (k - 1))))
      hBetaHalfPos.le
  -- Combine the three lifted-gradient coordinates under one fixed comparison.
  rw [hGradient]
  calc
    _ ≤ ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1) +
            (params.rho : ℝ) • c (run.point (k + 1)))‖ +
          ‖c (run.point (k + 1))‖ +
            ‖(params.beta / 2 : ℝ) • run.baseStep k‖ :=
      norm_liftedState_le _ _ _
    _ ≤ (1 + (params.rho : ℝ) * h.constraintGradientBound) * comparison *
          twoStep + comparison * twoStep +
            ((params.beta : ℝ) / 2) * twoStep :=
      add_le_add (add_le_add hShiftedStationarity hConstraint) hStepPart
    _ = B * (‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖) := by
      dsimp only [B, twoStep]
      ring

/-- Summability of adjacent corrected base-step
lengths implies summability of base steps together with multiplier increments. -/
private lemma summableBaseStepAndMultiplierIncrement_of_summableTwoStep
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (hTwoStep : Summable
      (fun k ↦ ‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖)) :
    Summable (fun k ↦ ‖run.baseStep k‖ +
      ‖run.multiplier (k + 1) - run.multiplier k‖) := by
  let coefficient := multiplierPrimalConstant h params.delta params.beta
    params.rho params.multiplierBound
  let comparison := coefficient + 1
  have hCoefficient : 0 ≤ coefficient := by
    dsimp only [coefficient]
    rw [multiplierPrimalConstant_def]
    positivity
  have hComparison : 0 ≤ comparison := by
    dsimp only [comparison]
    linarith
  have hComparisonSq : coefficient ≤ comparison ^ 2 := by
    dsimp only [comparison]
    nlinarith [sq_nonneg coefficient]
  have hShiftedTwoStep : Summable
      (fun k ↦ ‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) := by
    simpa only [Nat.add_sub_cancel] using (summable_nat_add_iff 1).2 hTwoStep
  have hDominating : Summable (fun k ↦
      (comparison + 1) * (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖)) :=
    hShiftedTwoStep.mul_left (comparison + 1)
  rw [← summable_nat_add_iff 1]
  apply hDominating.of_nonneg_of_le
  · intro k
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro k
    have hkPos : 1 ≤ k + 1 := by omega
    have hkLt : k + 1 < k + 2 := by omega
    have hMultiplierSq := run.norm_multiplier_succ_sub_sq_le h params
      (allPrefixesAdmissible h params h_region run (k + 2))
      hkPos hkLt
    have hTwoStepSquare :
        ‖run.baseStep (k + 1)‖ ^ 2 + ‖run.baseStep k‖ ^ 2 ≤
          (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg (run.baseStep (k + 1)))
        (norm_nonneg (run.baseStep k))]
    have hMultiplierSquareBound :
        ‖run.multiplier (k + 2) - run.multiplier (k + 1)‖ ^ 2 ≤
          (comparison *
            (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖)) ^ 2 := by
      calc
        _ ≤ coefficient *
            (‖run.baseStep (k + 1)‖ ^ 2 + ‖run.baseStep k‖ ^ 2) := by
          simpa only [coefficient, Nat.add_sub_cancel] using hMultiplierSq
        _ ≤ coefficient *
            (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hTwoStepSquare hCoefficient
        _ ≤ comparison ^ 2 *
            (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hComparisonSq (sq_nonneg _)
        _ = (comparison *
            (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖)) ^ 2 := by ring
    have hMultiplierBound :
        ‖run.multiplier (k + 2) - run.multiplier (k + 1)‖ ≤
          comparison *
            (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) :=
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hComparison
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))).1
            hMultiplierSquareBound
    have hStepBound :
        ‖run.baseStep (k + 1)‖ ≤
          ‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    have hCombined :
        ‖run.baseStep (k + 1)‖ +
            ‖run.multiplier (k + 2) - run.multiplier (k + 1)‖ ≤
          (comparison + 1) *
            (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) := by
      calc
        _ ≤ (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) +
              comparison *
                (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) :=
          add_le_add hStepBound hMultiplierBound
        _ = (comparison + 1) *
              (‖run.baseStep (k + 1)‖ + ‖run.baseStep k‖) := by ring
    simpa only [Nat.add_assoc] using hCombined

/-- A nonnegative sequence is summable when twice
each successor is controlled by its predecessor and a telescoping potential. -/
private lemma summable_of_two_mul_shift_le
    (d q : ℕ → ℝ)
    (hDNonneg : ∀ k, 0 ≤ d k)
    (hQNonneg : ∀ k, 0 ≤ q k)
    (hRecurrence : ∀ k, 2 * d (k + 1) ≤ d k + q k - q (k + 1)) :
    Summable d := by
  have hPartial : ∀ k,
      (∑ i ∈ Finset.range (k + 1), d i) + d k + q k ≤ 2 * d 0 + q 0 := by
    intro k
    induction k with
    | zero =>
        rw [Finset.sum_range_one]
        ring_nf
        exact le_rfl
    | succ k hk =>
        rw [Finset.sum_range_succ]
        have hStep := hRecurrence k
        nlinarith
  -- Drop the nonnegative boundary terms from the uniform partial-sum bound.
  apply summable_of_sum_range_le (c := 2 * d 0 + q 0) hDNonneg
  intro k
  cases k with
  | zero =>
      have hDZero := hDNonneg 0
      have hQZero := hQNonneg 0
      simp only [Finset.range_zero, Finset.sum_empty]
      nlinarith
  | succ k =>
      have hBoundary := add_nonneg (hDNonneg k) (hQNonneg k)
      have hBound := hPartial k
      nlinarith

/-- Corrected compactness and the KL property imply
summability of base-step lengths together with multiplier increments. -/
private lemma summableBaseStepAndMultiplierIncrement
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (LALM.liftedEnergy f c params.rho params.beta) atTop
        run.liftedIterate) :
    Summable (fun k ↦ ‖run.baseStep k‖ +
      ‖run.multiplier (k + 1) - run.multiplier k‖) := by
  -- Compact containment and corrected lifted sufficient decrease establish the
  -- global rank used by the KL recurrence.
  obtain ⟨K, hKCompact, hKSubset, hKRange⟩ :=
    existsCompactLiftedIterateRange h params h_region run h_compact
  let length : ℕ → ℝ :=
    fun k ↦ ‖run.baseStep k‖ + ‖run.baseStep (k - 1)‖
  have hLengthNonneg : ∀ k, 0 ≤ length k :=
    fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hEnergyContinuous := continuousOn_liftedEnergy h params.rho params.beta
  let energy : LiftedState n m → ℝ :=
    LALM.liftedEnergy f c params.rho params.beta
  let energyTail : ℕ → ℝ := fun k ↦ energy (run.liftedIterate (k + 1))
  have hEnergyTailAntitone : Antitone energyTail := by
    apply antitone_nat_of_succ_le
    intro k
    have hk : 1 ≤ k + 1 := by omega
    have hStep := liftedEnergyDescent h params h_region run (k + 1) hk
    have hCoefficientNonneg : 0 ≤ (params.beta : ℝ) / 16 := by
      positivity
    have hLengthSquareNonneg :
        0 ≤ (‖run.baseStep (k + 1)‖ +
          ‖run.baseStep (k + 1 - 1)‖) ^ 2 := sq_nonneg _
    dsimp only [energyTail, energy]
    nlinarith
  have hEnergyTailBddBelow : BddBelow (Set.range energyTail) := by
    have hCompactImage : BddBelow (energy '' K) :=
      hKCompact.bddBelow_image (hEnergyContinuous.mono hKSubset)
    apply hCompactImage.mono
    rintro y ⟨k, rfl⟩
    exact ⟨run.liftedIterate (k + 1), hKRange (k + 1), rfl⟩
  let energyLimit : ℝ := ⨅ k, energyTail k
  have hEnergyTailTendsto : Tendsto energyTail atTop (𝓝 energyLimit) :=
    tendsto_atTop_ciInf hEnergyTailAntitone hEnergyTailBddBelow
  have hEnergyTendsto :
      Tendsto (fun k ↦ energy (run.liftedIterate k)) atTop
        (𝓝 energyLimit) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [energyTail] using hEnergyTailTendsto
  have hClusterEnergy : ∀ xBar,
      MapClusterPt xBar atTop run.liftedIterate →
        energy xBar = energyLimit := by
    intro xBar hxBar
    obtain ⟨subsequence, hSubsequence, hLiftedSubsequence⟩ :=
      hxBar.tendsto_subseq
    have hxK : xBar ∈ K :=
      hKCompact.isClosed.mem_of_tendsto hLiftedSubsequence
        (Filter.Eventually.of_forall fun k ↦ hKRange (subsequence k))
    have hxRegion : xBar ∈ liftedRegularityRegion h := hKSubset hxK
    have hEnergyAtCluster : Tendsto
        (fun k ↦ energy (run.liftedIterate (subsequence k))) atTop
          (𝓝 (energy xBar)) := by
      have hEnergyAt : ContinuousAt energy xBar :=
        hEnergyContinuous.continuousAt
          ((isOpen_liftedRegularityRegion h).mem_nhds hxRegion)
      have hComposed := hEnergyAt.tendsto.comp hLiftedSubsequence
      simpa [Function.comp_def, energy] using hComposed
    have hEnergyAlongSubsequence : Tendsto
        (fun k ↦ energy (run.liftedIterate (subsequence k))) atTop
          (𝓝 energyLimit) :=
      hEnergyTendsto.comp hSubsequence.tendsto_atTop
    exact tendsto_nhds_unique hEnergyAtCluster hEnergyAlongSubsequence
  have hSummableLength : Summable length := by
    -- Uniformize the KL inequality on the compact cluster set, then compare
    -- its lifted gradient with the corrected adjacent-step length.
    obtain ⟨eta, hEtaPos, phi, hPhi, hUniformKL⟩ :=
      KurdykaLojasiewicz.eventually_uniformKL_of_compactCluster energy run.liftedIterate K
        hKCompact hKRange h_KL energyLimit hClusterEnergy
    obtain ⟨B, hBPos, hGradientBound⟩ :=
      norm_gradient_liftedEnergy_liftedIterate_succ_le h params h_region run
    let gap : ℕ → ℝ := fun k ↦ energyTail k - energyLimit
    let coefficient : ℝ := (params.beta : ℝ) / 16
    let potential : ℕ → ℝ := fun k ↦
      (B / coefficient) * phi (gap k)
    have hCoefficientPos : 0 < coefficient := by
      dsimp only [coefficient]
      apply div_pos run.beta_pos
      norm_num
    have hGapNonneg : ∀ k, 0 ≤ gap k := by
      intro k
      dsimp only [gap]
      exact sub_nonneg.mpr
        (hEnergyTailAntitone.le_of_tendsto hEnergyTailTendsto k)
    have hGapAntitone : Antitone gap := by
      intro i j hij
      dsimp only [gap]
      exact sub_le_sub_right (hEnergyTailAntitone hij) energyLimit
    have hGapTendsto : Tendsto gap atTop (𝓝 0) := by
      have hConstant : Tendsto (fun _ : ℕ ↦ energyLimit) atTop
          (𝓝 energyLimit) := tendsto_const_nhds
      dsimp only [gap]
      simpa only [sub_self] using hEnergyTailTendsto.sub hConstant
    have hGapLt : ∀ᶠ k in atTop, gap k < eta :=
      hGapTendsto (Iio_mem_nhds hEtaPos)
    have hUniformKLShift : ∀ᶠ k in atTop,
        0 < gap k → gap k < eta →
          1 ≤ deriv phi (gap k) *
            ‖gradient energy (run.liftedIterate (k + 1))‖ := by
      have hShifted := (tendsto_add_atTop_nat 1) hUniformKL
      filter_upwards [hShifted] with k hk
      intro hGapPos hGapUpper
      apply hk
      · dsimp only [gap, energyTail] at hGapPos ⊢
        linarith
      · dsimp only [gap, energyTail] at hGapUpper ⊢
        linarith
    have hPhiSpec :=
      (KurdykaLojasiewicz.isDesingularizer_iff eta phi).1 hPhi
    have hEventualRecurrence : ∀ᶠ k in atTop,
        2 * length (k + 1) ≤
          length k + potential k - potential (k + 1) := by
      filter_upwards [hUniformKLShift, hGapLt, eventually_ge_atTop 1]
        with k hKLAt hGapUpper hk
      have hGapNextLe : gap (k + 1) ≤ gap k :=
        hGapAntitone (Nat.le_succ k)
      have hGapNextUpper : gap (k + 1) < eta :=
        hGapNextLe.trans_lt hGapUpper
      have hDescentStep : coefficient * length (k + 1) ^ 2 ≤
          gap k - gap (k + 1) := by
        have hkNext : 1 ≤ k + 1 := by omega
        have hStep :=
          liftedEnergyDescent h params h_region run (k + 1) hkNext
        dsimp only [coefficient, length, gap, energyTail, energy]
        nlinarith
      by_cases hGapZero : gap k = 0
      · have hGapNextZero : gap (k + 1) = 0 := by
          have hNextNonneg := hGapNonneg (k + 1)
          nlinarith
        have hLengthNextZero : length (k + 1) = 0 := by
          rw [hGapZero, hGapNextZero, sub_self] at hDescentStep
          have hProductZero : coefficient * length (k + 1) ^ 2 = 0 :=
            le_antisymm hDescentStep
              (mul_nonneg hCoefficientPos.le (sq_nonneg _))
          have hSquareZero : length (k + 1) ^ 2 = 0 :=
            (mul_eq_zero.mp hProductZero).resolve_left hCoefficientPos.ne'
          exact sq_eq_zero_iff.mp hSquareZero
        dsimp only [potential]
        rw [hGapZero, hGapNextZero, hPhiSpec.2.2.1, hLengthNextZero]
        simpa only [mul_zero, zero_mul, add_zero, sub_zero] using
          hLengthNonneg k
      · have hGapPos : 0 < gap k :=
          lt_of_le_of_ne (hGapNonneg k) (Ne.symm hGapZero)
        have hDerivPos : 0 < deriv phi (gap k) :=
          hPhiSpec.2.2.2.2.1 _ ⟨hGapPos, hGapUpper⟩
        have hRelative :
            1 ≤ deriv phi (gap k) * (B * length k) := by
          calc
            1 ≤ deriv phi (gap k) *
                ‖gradient energy (run.liftedIterate (k + 1))‖ :=
              hKLAt hGapPos hGapUpper
            _ ≤ deriv phi (gap k) * (B * length k) := by
              apply mul_le_mul_of_nonneg_left _ hDerivPos.le
              simpa only [energy, length] using hGradientBound k hk
        by_cases hGapEqual : gap (k + 1) = gap k
        · have hLengthNextZero : length (k + 1) = 0 := by
            rw [hGapEqual, sub_self] at hDescentStep
            have hProductZero : coefficient * length (k + 1) ^ 2 = 0 :=
              le_antisymm hDescentStep
                (mul_nonneg hCoefficientPos.le (sq_nonneg _))
            have hSquareZero : length (k + 1) ^ 2 = 0 :=
              (mul_eq_zero.mp hProductZero).resolve_left hCoefficientPos.ne'
            exact sq_eq_zero_iff.mp hSquareZero
          dsimp only [potential]
          rw [hGapEqual, hLengthNextZero]
          nlinarith [hLengthNonneg k]
        · have hGapStrict : gap (k + 1) < gap k :=
            lt_of_le_of_ne hGapNextLe hGapEqual
          have hGapMem : gap k ∈ Set.Ioo 0 eta := ⟨hGapPos, hGapUpper⟩
          have hDifferentiableWithin :
              DifferentiableWithinAt ℝ phi (Set.Ioo 0 eta) (gap k) := by
            apply (hPhiSpec.2.2.2.1 _ hGapMem).differentiableWithinAt
            norm_num
          have hDifferentiable : DifferentiableAt ℝ phi (gap k) :=
            hDifferentiableWithin.differentiableAt (isOpen_Ioo.mem_nhds hGapMem)
          have hSlope := hPhiSpec.2.2.2.2.2.deriv_le_slope
            ⟨hGapNonneg (k + 1), hGapNextUpper⟩
            ⟨hGapPos.le, hGapUpper⟩ hGapStrict hDifferentiable
          have hConcavityProduct :
              deriv phi (gap k) * (gap k - gap (k + 1)) ≤
                phi (gap k) - phi (gap (k + 1)) := by
            rw [slope_def_field] at hSlope
            exact (le_div_iff₀ (sub_pos.mpr hGapStrict)).1 hSlope
          have hPhiDrop : coefficient * deriv phi (gap k) *
                length (k + 1) ^ 2 ≤
              phi (gap k) - phi (gap (k + 1)) := by
            calc
              coefficient * deriv phi (gap k) * length (k + 1) ^ 2 =
                  deriv phi (gap k) *
                    (coefficient * length (k + 1) ^ 2) := by ring
              _ ≤ deriv phi (gap k) * (gap k - gap (k + 1)) :=
                mul_le_mul_of_nonneg_left hDescentStep hDerivPos.le
              _ ≤ phi (gap k) - phi (gap (k + 1)) := hConcavityProduct
          have hScaledSquare : coefficient * length (k + 1) ^ 2 ≤
              B * length k *
                (phi (gap k) - phi (gap (k + 1))) := by
            calc
              coefficient * length (k + 1) ^ 2 =
                  1 * (coefficient * length (k + 1) ^ 2) := by ring
              _ ≤ (deriv phi (gap k) * (B * length k)) *
                    (coefficient * length (k + 1) ^ 2) :=
                mul_le_mul_of_nonneg_right hRelative
                  (mul_nonneg hCoefficientPos.le (sq_nonneg _))
              _ = B * length k *
                  (coefficient * deriv phi (gap k) *
                    length (k + 1) ^ 2) := by ring
              _ ≤ B * length k *
                  (phi (gap k) - phi (gap (k + 1))) :=
                mul_le_mul_of_nonneg_left hPhiDrop
                  (mul_nonneg hBPos.le (hLengthNonneg k))
          let drop : ℝ :=
            (B / coefficient) * (phi (gap k) - phi (gap (k + 1)))
          have hDropNonneg : 0 ≤ drop := by
            dsimp only [drop]
            have hPhiDropNonneg :
                0 ≤ phi (gap k) - phi (gap (k + 1)) :=
              le_trans (mul_nonneg
                (mul_nonneg hCoefficientPos.le hDerivPos.le) (sq_nonneg _))
                hPhiDrop
            exact mul_nonneg (div_nonneg hBPos.le hCoefficientPos.le)
              hPhiDropNonneg
          have hSquareProduct : length (k + 1) ^ 2 ≤ length k * drop := by
            dsimp only [drop]
            calc
              length (k + 1) ^ 2 ≤
                  (B * length k *
                    (phi (gap k) - phi (gap (k + 1)))) / coefficient := by
                apply (le_div_iff₀ hCoefficientPos).2
                simpa only [mul_comm] using hScaledSquare
              _ = length k * ((B / coefficient) *
                    (phi (gap k) - phi (gap (k + 1)))) := by ring
          have hTwoSquare :
              (2 * length (k + 1)) ^ 2 ≤ (length k + drop) ^ 2 := by
            nlinarith [sq_nonneg (length k - drop)]
          have hTwoLengthNonneg : 0 ≤ 2 * length (k + 1) := by
            positivity
          have hTwoLength :
              2 * length (k + 1) ≤ length k + drop :=
            (sq_le_sq₀ hTwoLengthNonneg
              (add_nonneg (hLengthNonneg _) hDropNonneg)).1 hTwoSquare
          calc
            2 * length (k + 1) ≤ length k + drop := hTwoLength
            _ = length k + potential k - potential (k + 1) := by
              dsimp only [drop, potential]
              ring
    -- Shift past the eventual threshold and telescope the desingularized energy
    -- drops with the generic scalar summability lemma.
    have hEventualGood : ∀ᶠ k in atTop,
        (2 * length (k + 1) ≤
          length k + potential k - potential (k + 1)) ∧ gap k < eta :=
      hEventualRecurrence.and hGapLt
    obtain ⟨N, hTail⟩ := eventually_atTop.1 hEventualGood
    rw [← summable_nat_add_iff N]
    apply summable_of_two_mul_shift_le
      (fun k ↦ length (k + N)) (fun k ↦ potential (k + N))
    · intro k
      exact hLengthNonneg (k + N)
    · intro k
      have hNLe : N ≤ k + N := by omega
      have hGood := hTail (k + N) hNLe
      have hGapMem : gap (k + N) ∈ Set.Ico 0 eta :=
        ⟨hGapNonneg (k + N), hGood.2⟩
      dsimp only [potential]
      exact mul_nonneg (div_nonneg hBPos.le hCoefficientPos.le)
        (hPhiSpec.1 hGapMem)
    · intro k
      have hNLe : N ≤ k + N := by omega
      have hGood := hTail (k + N) hNLe
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hGood.1
  -- The corrected multiplier comparison converts adjacent base-step length to
  -- the base-step-plus-multiplier series.
  apply summableBaseStepAndMultiplierIncrement_of_summableTwoStep
    h params h_region run
  simpa only [length] using hSummableLength

/-- Compactness of the corrected sublevel and the
Kurdyka--Łojasiewicz property at every corrected lifted cluster point imply
finite point--multiplier length. -/
theorem summablePointAndMultiplierIncrement
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (LALM.liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    Summable (fun k ↦ ‖run.point (k + 1) - run.point k‖ +
      ‖run.multiplier (k + 1) - run.multiplier k‖) := by
  -- First separate the two nonnegative components of the corrected KL length.
  have hLength :=
    summableBaseStepAndMultiplierIncrement h params h_region run h_compact h_KL
  have hBaseStep : Summable (fun k ↦ ‖run.baseStep k‖) :=
    hLength.of_nonneg_of_le (fun k ↦ norm_nonneg (run.baseStep k))
      (fun k ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hMultiplier : Summable
      (fun k ↦ ‖run.multiplier (k + 1) - run.multiplier k‖) :=
    hLength.of_nonneg_of_le (fun k ↦ norm_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hFactorNonneg : 0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hScaledBaseStep : Summable
      (fun k ↦ displacementFactor h params.delta * ‖run.baseStep k‖) :=
    hBaseStep.mul_left (displacementFactor h params.delta)
  have hPoint : Summable
      (fun k ↦ ‖run.point (k + 1) - run.point k‖) := by
    apply hScaledBaseStep.of_nonneg_of_le
    · intro k
      exact norm_nonneg _
    · intro k
      have hPrefix := allPrefixesAdmissible h params h_region run (k + 1)
      have hTransition := (run.isAdmissiblePrefix_iff h (k + 1)).1 hPrefix k
        (Nat.lt_succ_self k)
      have hBaseStepBound := run.norm_baseStep_le h params hPrefix
        (Nat.lt_succ_self k)
      have hDisplacement := displacement_le h params.delta (run.point k)
        (run.baseStep k) hTransition hBaseStepBound
      rw [← run.point_succ k] at hDisplacement
      exact hDisplacement
  -- Add the transported primal series to the multiplier-increment series.
  exact hPoint.add hMultiplier

/-- Finite corrected KL length yields a lifted KKT
limit whose preceding base-step coordinate vanishes. -/
private theorem existsLiftedKKTLimit
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (LALM.liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    ∃ limit : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      KKT.IsPair f c limit.1 limit.2 ∧
        Tendsto run.liftedIterate atTop
          (𝓝 (liftedState limit.1 limit.2 0)) := by
  -- Separate the corrected base-step length and both physical trajectory
  -- components from the two finite-length theorems.
  have hBaseLength :=
    summableBaseStepAndMultiplierIncrement h params h_region run h_compact h_KL
  have hBaseStepNorm : Summable (fun k ↦ ‖run.baseStep k‖) :=
    hBaseLength.of_nonneg_of_le (fun k ↦ norm_nonneg (run.baseStep k))
      (fun k ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hPairLength :=
    summablePointAndMultiplierIncrement h params h_region run h_compact h_KL
  have hPointIncrementNorm :
      Summable (fun k ↦ ‖run.point (k + 1) - run.point k‖) :=
    hPairLength.of_nonneg_of_le (fun k ↦ norm_nonneg _)
      (fun k ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hMultiplierIncrementNorm :
      Summable (fun k ↦ ‖run.multiplier (k + 1) - run.multiplier k‖) :=
    hPairLength.of_nonneg_of_le (fun k ↦ norm_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hPointDistance :
      Summable (fun k ↦ dist (run.point k) (run.point k.succ)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hPointIncrementNorm
  have hMultiplierDistance :
      Summable (fun k ↦ dist (run.multiplier k) (run.multiplier k.succ)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hMultiplierIncrementNorm
  -- Completeness converts finite total variation into limits of the primal and
  -- multiplier sequences; summability also makes the base step vanish.
  obtain ⟨xStar, hPoint⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hPointDistance)
  obtain ⟨multiplierStar, hMultiplier⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hMultiplierDistance)
  have hBaseStep : Tendsto run.baseStep atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hBaseStepNorm.tendsto_atTop_zero
  have hPreviousBaseStep : Tendsto (fun k ↦ run.baseStep (k - 1)) atTop (𝓝 0) :=
    hBaseStep.comp (tendsto_sub_atTop_nat 1)
  have hLifted : Tendsto run.liftedIterate atTop
      (𝓝 (liftedState xStar multiplierStar 0)) := by
    have hCoordinates := hPoint.prodMk_nhds
      (hMultiplier.prodMk_nhds hPreviousBaseStep)
    have hAssembly : Continuous
        (fun z : EuclideanSpace ℝ (Fin n) ×
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
          liftedState z.1 z.2.1 z.2.2) := by
      unfold liftedState
      fun_prop
    have hAssembled :=
      (hAssembly.tendsto (xStar, multiplierStar, 0)).comp hCoordinates
    apply hAssembled.congr
    intro k
    simp only [Function.comp_apply, run.liftedIterate_apply]
  obtain ⟨K, hKCompact, hKSubset, hKRange⟩ :=
    existsCompactLiftedIterateRange h params h_region run h_compact
  have hLiftedLimitMemK : liftedState xStar multiplierStar 0 ∈ K :=
    hKCompact.isClosed.mem_of_tendsto hLifted
      (Filter.Eventually.of_forall hKRange)
  have hLiftedLimitRegion :
      liftedState xStar multiplierStar 0 ∈ liftedRegularityRegion h :=
    hKSubset hLiftedLimitMemK
  have hPairLimitRegion : (xStar, multiplierStar) ∈ KKT.regularityPairRegion h := by
    change xStar ∈ h.region
    exact hLiftedLimitRegion
  -- The corrected residual comparison and the two vanishing adjacent base
  -- steps force the residual at the successor iterates to zero.
  let comparison := Residual.comparisonConstant
    (primalComparisonConstant h params.delta params.beta params.rho
      params.multiplierBound)
    (multiplierPrimalConstant h params.delta params.beta params.rho
      params.multiplierBound) params.rho
  have hBaseStepNormZero : Tendsto (fun k ↦ ‖run.baseStep k‖) atTop (𝓝 0) :=
    hBaseStepNorm.tendsto_atTop_zero
  have hPreviousBaseStepNormZero :
      Tendsto (fun k ↦ ‖run.baseStep (k - 1)‖) atTop (𝓝 0) :=
    hBaseStepNormZero.comp (tendsto_sub_atTop_nat 1)
  have hComparisonZero :
      Tendsto (fun k ↦ comparison *
        (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [pow_two, zero_mul, add_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ comparison) atTop (𝓝 comparison)).mul
        ((hBaseStepNormZero.pow 2).add (hPreviousBaseStepNormZero.pow 2))
  have hResidualSqBound : ∀ᶠ k in atTop,
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
        comparison * (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact residual_sq_le h params run
      (allPrefixesAdmissible h params h_region run (k + 1)) hk
        (Nat.lt_succ_self k)
  have hResidualSq : Tendsto (fun k ↦
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k ↦ sq_nonneg _) hResidualSqBound
      hComparisonZero
  have hResidual : Tendsto (fun k ↦
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)))
      atTop (𝓝 0) := by
    have hSqrt : Tendsto (fun k ↦ Real.sqrt
        (KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2))
        atTop (𝓝 0) := by
      have hComposed := (Real.continuous_sqrt.tendsto 0).comp hResidualSq
      have hAtZero : Tendsto ((fun x ↦ Real.sqrt x) ∘ fun k ↦
          KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2)
          atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using hComposed
      apply hAtZero.congr
      intro k
      rfl
    apply hSqrt.congr
    intro k
    apply Real.sqrt_sq
    rw [KKT.residual_def]
    exact Real.sqrt_nonneg _
  -- Continuity identifies the residual limit, so the limiting primal and
  -- multiplier coordinates satisfy the exact KKT equations.
  have hPair := hPoint.prodMk_nhds hMultiplier
  have hPairSucc := hPair.comp (tendsto_add_atTop_nat 1)
  have hResidualAtLimit : Tendsto (fun k ↦
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1))) atTop
      (𝓝 (KKT.residual f c xStar multiplierStar)) := by
    have hResidualContinuousAt : ContinuousAt
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          KKT.residual f c z.1 z.2) (xStar, multiplierStar) :=
      (KKT.continuousOn_residual h).continuousAt
        ((KKT.isOpen_regularityPairRegion h).mem_nhds hPairLimitRegion)
    have hContinuous := hResidualContinuousAt.tendsto.comp hPairSucc
    apply hContinuous.congr
    intro k
    simp only [Function.comp_apply]
  have hResidualZero : KKT.residual f c xStar multiplierStar = 0 :=
    tendsto_nhds_unique hResidualAtLimit hResidual
  have hKKT : KKT.IsPair f c xStar multiplierStar := by
    have hResidualLe : KKT.residual f c xStar multiplierStar ≤ 0 := by
      rw [hResidualZero]
    have hApproximate : KKT.IsApproximatePair f c 0 xStar multiplierStar :=
      KKT.IsApproximatePair.of_residual_le hResidualLe
    apply (KKT.isPair_iff f c xStar multiplierStar).2
    constructor
    · have hStationarityNorm :
          ‖KKT.stationarity f c xStar multiplierStar‖ = 0 := by
        apply norm_le_zero_iff.mp
        simpa using hApproximate.stationarity_le
      exact norm_eq_zero.mp hStationarityNorm
    · have hFeasibilityNorm : ‖c xStar‖ = 0 := by
        apply norm_le_zero_iff.mp
        simpa using hApproximate.feasibility_le
      exact norm_eq_zero.mp hFeasibilityNorm
  exact ⟨(xStar, multiplierStar), hKKT, hLifted⟩

/-- Under the same compactness and KL conditions, the full
corrected point--multiplier sequence converges to a KKT pair. -/
theorem existsKKTLimit
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (h_region : DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (LALM.liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    ∃ limit : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      KKT.IsPair f c limit.1 limit.2 ∧
        Tendsto (fun k ↦ (run.point k, run.multiplier k)) atTop (𝓝 limit) := by
  -- Project the lifted KKT limit onto the primal and multiplier coordinates.
  obtain ⟨limit, hLimit, hLifted⟩ :=
    existsLiftedKKTLimit h params h_region run h_compact h_KL
  exact ⟨limit, hLimit,
    run.pairTendsto_of_liftedTendsto limit.1 limit.2 hLifted⟩

end Run

end LALM.Correction

end
