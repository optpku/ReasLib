/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Gradient
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.LiftedState
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunLocalization
import all ReasLib.Optimization.EqualityConstrained.KKT
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Descent
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.MultiplierBounds
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.PrefixBounds
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Residual
import ReasLib.Analysis.Series.SummationByParts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the deterministic base method

For a deterministic linearized augmented Lagrangian run satisfying the
region condition, descent of the lifted energy and a gradient bound in
terms of two consecutive steps allow the use of the gradient
Kurdyka–Łojasiewicz property. Compactness of the deterministic sublevel and
this property at each lifted cluster point give summability of the primal
step lengths and the multiplier increment lengths.

The full primal and multiplier sequence converges to a Karush–Kuhn–Tucker
pair. The lifted sequence converges with its stored step equal to zero in
the limit.
-/

public section

open Filter Set Topology
open scoped LALM NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- Along a localized base run, the squared multiplier increment is controlled
by the two successive squared primal step lengths. -/
private theorem baseMultiplierIncrement_sq_le
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) (hk : 1 ≤ k) :
    ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 ≤
      _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
        params.multiplierBound * (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
  have hSegments := (run.isAdmissible_iff h).1 (baseAdmissible h params h_region run)
  exact run.norm_multiplier_succ_sub_sq_le_of_step_bounds h params.delta
    params.multiplierBound hk (hSegments k) (hSegments (k - 1))
    (baseNormStep_le h params h_region run k)
    (baseNormStep_le h params h_region run (k - 1))
    (baseNormMultiplier_le h params h_region run k)

/-- Along a localized base run, the squared residual at the next iterate is
controlled by the two successive squared primal step lengths. -/
private theorem baseResidual_sq_le
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (k : ℕ) (hk : 1 ≤ k) :
    KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
      residualComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound * (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
  have hSegments := (run.isAdmissible_iff h).1 (baseAdmissible h params h_region run)
  exact run.residual_sq_le_of_step_bounds h params.delta params.multiplierBound hk
    (hSegments k) (hSegments (k - 1))
    (baseNormStep_le h params h_region run k)
    (baseNormStep_le h params h_region run (k - 1))
    (baseNormMultiplier_le h params h_region run k)
    (baseNormMultiplier_le h params h_region run (k + 1))

/-- The lifted energy controls the square of the
natural two-step trajectory length. -/
private lemma liftedEnergyDescent
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hk : 1 ≤ k) :
    (params.beta / 16) * (‖run.step k‖ + ‖run.step (k - 1)‖) ^ 2 ≤
      liftedEnergy f c params.rho params.beta (run.liftedIterate k) -
        liftedEnergy f c params.rho params.beta (run.liftedIterate (k + 1)) := by
  have hSegments := (run.isAdmissible_iff h).1 (baseAdmissible h params h_region run)
  have heffective := run.norm_effectiveMultiplier_le
    params.norm_multiplier₀_le params.initialResidual_le k
    (fun j _ ↦ baseNormMultiplier_le h params h_region run j)
  have hchange := run.augmentedLagrangianChange_le_of_bounds h k
    (hSegments k) (baseNormStep_le h params h_region run k) heffective
  rw [← _root_.LALM.modelConstant_def h (params.delta : ℝ) (params.rho : ℝ)
    (params.multiplierBound : ℝ)] at hchange
  have hmodelTerm :=
    mul_le_mul_of_nonneg_right params.modelConstant_le (sq_nonneg ‖run.step k‖)
  have hpenaltyNonneg :
      0 ≤ ((params.rho : ℝ) / 2) * ‖fderiv ℝ c (run.point k) (run.step k)‖ ^ 2 :=
    mul_nonneg (div_nonneg run.rho_pos.le (by norm_num)) (sq_nonneg _)
  have hproximalNonneg : 0 ≤ (params.beta : ℝ) * ‖run.step k‖ ^ 2 :=
    mul_nonneg run.beta_pos.le (sq_nonneg _)
  have hLagrangian :
      ℒ[f, c; params.rho](run.point (k + 1), run.multiplier k) ≤
        ℒ[f, c; params.rho](run.point k, run.multiplier k) -
          (params.beta / 2) * ‖run.step k‖ ^ 2 := by
    nlinarith only [hchange, hmodelTerm, hpenaltyNonneg, hproximalNonneg]
  have hMultiplier := baseMultiplierIncrement_sq_le h params h_region run k hk
  have hMultiplierDiv :
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho ≤
        (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
            (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    exact (div_le_div_iff_of_pos_right run.rho_pos).2 hMultiplier |>.trans_eq (by ring)
  have hCoefficient := multiplierPrimalConstant_div_rho_le_beta_div_eight h params
  have hCorrection :
      (_root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
          params.multiplierBound / params.rho) *
            (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) ≤
        (params.beta / 8) *
            (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hCoefficient
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hTwoStepSquare :
      (‖run.step k‖ + ‖run.step (k - 1)‖) ^ 2 ≤
        2 * (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖run.step k‖ - ‖run.step (k - 1)‖)]
  -- Expand the two lifted energies once; all correction terms now combine linearly.
  rw [liftedIterate_apply, liftedIterate_apply, liftedEnergy_liftedState,
    liftedEnergy_liftedState, Nat.add_sub_cancel,
    augmentedLagrangian_multiplier_succ_eq run]
  nlinarith [run.beta_pos]

/-- All lifted iterates lie in one compact subset of
the lifted finite-dimensional state space. -/
private lemma existsCompactLiftedIterateRange
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (Base.deterministicSublevel h params)) :
    ∃ K : Set (LiftedState n m), IsCompact K ∧
      K ⊆ liftedRegularityRegion h ∧ ∀ k, run.liftedIterate k ∈ K := by
  let source : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin n)) :=
    (Base.deterministicSublevel h params ×ˢ
      Metric.closedBall 0 params.multiplierBound) ×ˢ
        Metric.closedBall 0 params.delta
  let assemble :
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin n)) → LiftedState n m :=
    fun z ↦ liftedState z.1.1 z.1.2 z.2
  have hSource : IsCompact source := by
    -- The primal sublevel is compact by hypothesis and both uniform norm bounds
    -- give compact Euclidean closed balls.
    exact (h_compact.prod (isCompact_closedBall 0 params.multiplierBound)).prod
      (isCompact_closedBall 0 params.delta)
  have hAssemble : Continuous assemble := by
    -- `liftedState` is the canonical nested `L²` product homeomorphism.
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((WithLp.prod_continuous_toLp 2 _ _).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  refine ⟨assemble '' source, hSource.image hAssemble, ?_, fun k ↦ ?_⟩
  · rintro u ⟨z, hz, rfl⟩
    change z.1.1 ∈ h.region
    apply (Base.deterministicRegionCondition_iff h params).1 h_region
    exact Metric.self_subset_cthickening (Base.deterministicSublevel h params) hz.1.1
  -- Use the global point, multiplier, and step bounds as the image witness.
  rw [liftedIterate_apply]
  refine ⟨((run.point k, run.multiplier k), run.step (k - 1)), ?_, rfl⟩
  change ((run.point k ∈ Base.deterministicSublevel h params ∧
      run.multiplier k ∈ Metric.closedBall 0 params.multiplierBound) ∧
        run.step (k - 1) ∈ Metric.closedBall 0 params.delta)
  refine ⟨⟨basePoint_mem_deterministicSublevel h params h_region run k, ?_⟩, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
      baseNormMultiplier_le h params h_region run k
  · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
      baseNormStep_le h params h_region run (k - 1)

/-- The lifted gradient at iterate `k + 1` is
bounded by a fixed multiple of the natural two-step length at `k`. -/
private lemma norm_gradient_liftedEnergy_liftedIterate_succ_le
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, 1 ≤ k →
      ‖gradient (liftedEnergy f c params.rho params.beta)
        (run.liftedIterate (k + 1))‖ ≤
          B * (‖run.step k‖ + ‖run.step (k - 1)‖) := by
  -- Enlarge the residual coefficient once so componentwise square bounds turn
  -- into linear bounds by the same two-step trajectory length.
  let residualCoefficient := residualComparisonConstant h params.delta params.beta
    params.rho params.multiplierBound
  let comparison := residualCoefficient + 1
  let B := (2 + (params.rho : ℝ) * h.constraintGradientBound) * comparison +
    (params.beta : ℝ) / 2
  have hResidualCoefficient : 0 ≤ residualCoefficient :=
    residualComparisonConstant_nonneg h params.delta params.beta params.rho params.multiplierBound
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
  let twoStep := ‖run.step k‖ + ‖run.step (k - 1)‖
  have hTwoStepNonneg : 0 ≤ twoStep := by
    dsimp only [twoStep]
    positivity
  have hTwoStepSquare :
      ‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2 ≤ twoStep ^ 2 := by
    dsimp only [twoStep]
    nlinarith [mul_nonneg (norm_nonneg (run.step k))
      (norm_nonneg (run.step (k - 1)))]
  have hResidualSquare := baseResidual_sq_le h params h_region run k hk
  have hResidualComponents :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 +
          ‖c (run.point (k + 1))‖ ^ 2 ≤
        residualCoefficient *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    rw [KKT.residual_def, Real.sq_sqrt
      (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hResidualSquare
    simpa only [residualCoefficient] using hResidualSquare
  have hStationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 ≤
        (comparison * twoStep) ^ 2 := by
    calc
      _ ≤ residualCoefficient *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) :=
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
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := hResidualComponents
      _ ≤ residualCoefficient * twoStep ^ 2 :=
        mul_le_mul_of_nonneg_left hTwoStepSquare hResidualCoefficient
      _ ≤ comparison ^ 2 * twoStep ^ 2 :=
        mul_le_mul_of_nonneg_right hComparisonSquare (sq_nonneg _)
      _ = (comparison * twoStep) ^ 2 := by ring
  have hStationarity :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ≤
        comparison * twoStep :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hComparisonNonneg hTwoStepNonneg)).1
      hStationaritySquare
  have hConstraint : ‖c (run.point (k + 1))‖ ≤ comparison * twoStep :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hComparisonNonneg hTwoStepNonneg)).1
      hConstraintSquare
  have hSegments := (run.isAdmissible_iff h).1 (baseAdmissible h params h_region run)
  have hPointMem : run.point (k + 1) ∈ h.region :=
    hSegments k (right_mem_segment ℝ _ _)
  have hOperator := h.norm_constraintGradient_le (run.point (k + 1)) hPointMem
  have hCorrection :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1))
          ((params.rho : ℝ) • c (run.point (k + 1)))‖ ≤
        (params.rho : ℝ) * h.constraintGradientBound * comparison * twoStep := by
    calc
      _ ≤ ‖EqualityConstrained.constraintGradient c (run.point (k + 1))‖ *
          ‖(params.rho : ℝ) • c (run.point (k + 1))‖ :=
        (EqualityConstrained.constraintGradient c (run.point (k + 1))).le_opNorm _
      _ = ‖EqualityConstrained.constraintGradient c (run.point (k + 1))‖ *
          ((params.rho : ℝ) * ‖c (run.point (k + 1))‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
      _ ≤ h.constraintGradientBound *
          ((params.rho : ℝ) * ‖c (run.point (k + 1))‖) :=
        mul_le_mul_of_nonneg_right hOperator (mul_nonneg run.rho_pos.le (norm_nonneg _))
      _ ≤ h.constraintGradientBound *
          ((params.rho : ℝ) * (comparison * twoStep)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hConstraint run.rho_pos.le)
          (NNReal.coe_nonneg h.constraintGradientBound)
      _ = (params.rho : ℝ) * h.constraintGradientBound * comparison * twoStep := by ring
  -- The exact lifted-gradient formula separates the shifted stationarity,
  -- feasibility, and stored-step coordinates before their norms are combined.
  have hShiftedStationarity :
      ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1) +
            (params.rho : ℝ) • c (run.point (k + 1)))‖ ≤
        (1 + (params.rho : ℝ) * h.constraintGradientBound) * comparison * twoStep := by
    have hIdentity :
        KKT.stationarity f c (run.point (k + 1))
            (run.multiplier (k + 1) +
              (params.rho : ℝ) • c (run.point (k + 1))) =
          KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1)) +
            EqualityConstrained.constraintGradient c (run.point (k + 1))
              ((params.rho : ℝ) • c (run.point (k + 1))) := by
      simp only [KKT.stationarity_def, map_add]
      abel
    rw [hIdentity]
    exact (norm_add_le _ _).trans (add_le_add hStationarity hCorrection) |>.trans_eq (by ring)
  have hGradient :
      gradient (liftedEnergy f c params.rho params.beta)
          (run.liftedIterate (k + 1)) =
        liftedState
          (KKT.stationarity f c (run.point (k + 1))
            (run.multiplier (k + 1) +
              (params.rho : ℝ) • c (run.point (k + 1))))
          (c (run.point (k + 1))) ((params.beta / 2 : ℝ) • run.step k) := by
    rw [liftedIterate_apply, Nat.add_sub_cancel]
    exact (hasGradientAt_liftedEnergy_liftedState h params.rho params.beta
      (run.point (k + 1)) (run.step k) (run.multiplier (k + 1)) hPointMem).gradient
  have hStepPart : ‖(params.beta / 2 : ℝ) • run.step k‖ ≤
      ((params.beta : ℝ) / 2) * twoStep := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos run.beta_pos (by norm_num))]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg (run.step (k - 1)))) (by positivity)
  rw [hGradient]
  calc
    _ ≤ ‖KKT.stationarity f c (run.point (k + 1))
          (run.multiplier (k + 1) +
            (params.rho : ℝ) • c (run.point (k + 1)))‖ +
          ‖c (run.point (k + 1))‖ + ‖(params.beta / 2 : ℝ) • run.step k‖ :=
      norm_liftedState_le _ _ _
    _ ≤ (1 + (params.rho : ℝ) * h.constraintGradientBound) * comparison * twoStep +
          comparison * twoStep + ((params.beta : ℝ) / 2) * twoStep :=
      add_le_add (add_le_add hShiftedStationarity hConstraint) hStepPart
    _ = B * (‖run.step k‖ + ‖run.step (k - 1)‖) := by
      dsimp only [B, twoStep]
      ring

/-- Summability of the natural two-step length implies
summability of primal steps together with multiplier increments. -/
private lemma summableStepAndMultiplierIncrement_of_summableTwoStep
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (hTwoStep : Summable (fun k ↦ ‖run.step k‖ + ‖run.step (k - 1)‖)) :
    Summable (fun k ↦
      ‖run.step k‖ + ‖run.multiplier (k + 1) - run.multiplier k‖) := by
  let coefficient := _root_.LALM.multiplierPrimalConstant h params.delta params.beta params.rho
    params.multiplierBound
  let comparison := coefficient + 1
  have hCoefficient : 0 ≤ coefficient := by
    dsimp only [coefficient]
    rw [_root_.LALM.multiplierPrimalConstant_def]
    positivity
  have hComparison : 0 ≤ comparison := by
    dsimp only [comparison]
    linarith
  have hComparisonSq : coefficient ≤ comparison ^ 2 := by
    dsimp only [comparison]
    nlinarith [sq_nonneg coefficient]
  have hShiftedTwoStep :
      Summable (fun k ↦ ‖run.step (k + 1)‖ + ‖run.step k‖) := by
    simpa only [Nat.add_sub_cancel] using (summable_nat_add_iff 1).2 hTwoStep
  have hDominating : Summable (fun k ↦
      (comparison + 1) * (‖run.step (k + 1)‖ + ‖run.step k‖)) :=
    hShiftedTwoStep.mul_left (comparison + 1)
  rw [← summable_nat_add_iff 1]
  apply hDominating.of_nonneg_of_le
  · intro k
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro k
    have hMultiplierSq :=
      baseMultiplierIncrement_sq_le h params h_region run (k + 1) (Nat.succ_pos k)
    have hTwoStepSquare :
        ‖run.step (k + 1)‖ ^ 2 + ‖run.step k‖ ^ 2 ≤
          (‖run.step (k + 1)‖ + ‖run.step k‖) ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg (run.step (k + 1))) (norm_nonneg (run.step k))]
    have hMultiplierSquareBound :
        ‖run.multiplier (k + 2) - run.multiplier (k + 1)‖ ^ 2 ≤
          (comparison * (‖run.step (k + 1)‖ + ‖run.step k‖)) ^ 2 := by
      calc
        ‖run.multiplier (k + 2) - run.multiplier (k + 1)‖ ^ 2 ≤
            coefficient * (‖run.step (k + 1)‖ ^ 2 + ‖run.step k‖ ^ 2) := by
          simpa only [coefficient, Nat.add_sub_cancel] using hMultiplierSq
        _ ≤ coefficient * (‖run.step (k + 1)‖ + ‖run.step k‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hTwoStepSquare hCoefficient
        _ ≤ comparison ^ 2 * (‖run.step (k + 1)‖ + ‖run.step k‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hComparisonSq (sq_nonneg _)
        _ = (comparison * (‖run.step (k + 1)‖ + ‖run.step k‖)) ^ 2 := by ring
    have hMultiplierBound :
        ‖run.multiplier (k + 2) - run.multiplier (k + 1)‖ ≤
          comparison * (‖run.step (k + 1)‖ + ‖run.step k‖) :=
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hComparison (add_nonneg (norm_nonneg _) (norm_nonneg _)))).1
          hMultiplierSquareBound
    have hStepBound :
        ‖run.step (k + 1)‖ ≤ ‖run.step (k + 1)‖ + ‖run.step k‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    simpa only [Nat.add_assoc] using
      add_le_add hStepBound hMultiplierBound |>.trans_eq (by ring)

/-- For a deterministic base run satisfying the region condition, compactness of
the deterministic sublevel and the gradient Kurdyka--Łojasiewicz property at
every lifted cluster point imply summability of primal-step and
multiplier-increment lengths. -/
theorem summable_step_add_multiplierIncrement
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (Base.deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    Summable (fun k ↦
      ‖run.step k‖ + ‖run.multiplier (k + 1) - run.multiplier k‖) := by
  -- Compact containment and sufficient decrease establish the global KL setup.
  obtain ⟨K, hKCompact, hKSubset, hKRange⟩ :=
    existsCompactLiftedIterateRange h params h_region run h_compact
  let length : ℕ → ℝ := fun k ↦ ‖run.step k‖ + ‖run.step (k - 1)‖
  have hLengthNonneg : ∀ k, 0 ≤ length k :=
    fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hEnergyContinuous := continuousOn_liftedEnergy h params.rho params.beta
  let energy : LiftedState n m → ℝ :=
    liftedEnergy f c params.rho params.beta
  let energyTail : ℕ → ℝ := fun k ↦ energy (run.liftedIterate (k + 1))
  have hEnergyTailAntitone : Antitone energyTail := by
    apply antitone_nat_of_succ_le
    intro k
    have hStep := liftedEnergyDescent h params h_region run (k + 1) (by omega)
    have hCoefficientNonneg : 0 ≤ (params.beta : ℝ) / 16 := by
      positivity
    have hLengthSquareNonneg :
        0 ≤ (‖run.step (k + 1)‖ + ‖run.step (k + 1 - 1)‖) ^ 2 :=
      sq_nonneg _
    dsimp only [energyTail, energy]
    nlinarith
  have hEnergyTailBddBelow : BddBelow (Set.range energyTail) := by
    have hCompactImage : BddBelow (energy '' K) :=
      hKCompact.bddBelow_image (hEnergyContinuous.mono hKSubset)
    apply hCompactImage.mono
    rintro y ⟨k, rfl⟩
    exact ⟨run.liftedIterate (k + 1), hKRange (k + 1), rfl⟩
  let energyLimit : ℝ := ⨅ k, energyTail k
  have hEnergyTailTendsto : Tendsto energyTail atTop (𝓝 energyLimit) := by
    exact tendsto_atTop_ciInf hEnergyTailAntitone hEnergyTailBddBelow
  have hEnergyTendsto : Tendsto (fun k ↦ energy (run.liftedIterate k)) atTop
      (𝓝 energyLimit) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [energyTail] using hEnergyTailTendsto
  have hClusterEnergy : ∀ xBar,
      MapClusterPt xBar atTop run.liftedIterate → energy xBar = energyLimit := by
    intro xBar hxBar
    obtain ⟨subsequence, hSubsequence, hLiftedSubsequence⟩ := hxBar.tendsto_subseq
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
        (𝓝 energyLimit) := by
      exact hEnergyTendsto.comp hSubsequence.tendsto_atTop
    exact tendsto_nhds_unique hEnergyAtCluster hEnergyAlongSubsequence
  have hSummableLength : Summable length := by
    -- Compactness supplies a uniform KL chart. Relative error bounds the
    -- gradient by the two-step trajectory length at the preceding index.
    obtain ⟨eta, hEtaPos, phi, hPhi, hUniformKL⟩ :=
      KurdykaLojasiewicz.eventually_uniformKL_of_compactCluster energy run.liftedIterate K hKCompact
        hKRange h_KL energyLimit hClusterEnergy
    obtain ⟨B, hBPos, hGradientBound⟩ :=
      norm_gradient_liftedEnergy_liftedIterate_succ_le h params h_region run
    let gap : ℕ → ℝ := fun k ↦ energyTail k - energyLimit
    let coefficient : ℝ := (params.beta : ℝ) / 16
    let potential : ℕ → ℝ := fun k ↦
      (B / coefficient) * phi (gap k)
    have hCoefficientPos : 0 < coefficient := by
      dsimp only [coefficient]
      exact div_pos run.beta_pos (by norm_num)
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
      have hConstant : Tendsto (fun _ : ℕ ↦ energyLimit) atTop (𝓝 energyLimit) :=
        tendsto_const_nhds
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
        have hStep := liftedEnergyDescent h params h_region run (k + 1) (by omega)
        dsimp only [coefficient, length, gap, energyTail, energy] at ⊢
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
        simpa only [mul_zero, zero_mul, add_zero, sub_zero] using hLengthNonneg k
      · have hGapPos : 0 < gap k :=
          lt_of_le_of_ne (hGapNonneg k) (Ne.symm hGapZero)
        have hDerivPos : 0 < deriv phi (gap k) :=
          hPhiSpec.2.2.2.2.1 _ ⟨hGapPos, hGapUpper⟩
        have hRelative : 1 ≤
            deriv phi (gap k) * (B * length k) := by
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
          have hDifferentiable : DifferentiableAt ℝ phi (gap k) :=
            (hPhiSpec.2.2.2.1 _ ⟨hGapPos, hGapUpper⟩).differentiableWithinAt
              (by norm_num) |>.differentiableAt
                (isOpen_Ioo.mem_nhds ⟨hGapPos, hGapUpper⟩)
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
              B * length k * (phi (gap k) - phi (gap (k + 1))) := by
            calc
              coefficient * length (k + 1) ^ 2 =
                  1 * (coefficient * length (k + 1) ^ 2) := by ring
              _ ≤
                  (deriv phi (gap k) * (B * length k)) *
                    (coefficient * length (k + 1) ^ 2) :=
                mul_le_mul_of_nonneg_right hRelative
                  (mul_nonneg hCoefficientPos.le (sq_nonneg _))
              _ = B * length k *
                  (coefficient * deriv phi (gap k) * length (k + 1) ^ 2) := by ring
              _ ≤ B * length k *
                  (phi (gap k) - phi (gap (k + 1))) :=
                mul_le_mul_of_nonneg_left hPhiDrop
                  (mul_nonneg hBPos.le (hLengthNonneg k))
          let drop : ℝ :=
            (B / coefficient) * (phi (gap k) - phi (gap (k + 1)))
          have hDropNonneg : 0 ≤ drop := by
            dsimp only [drop]
            have hPhiDropNonneg : 0 ≤ phi (gap k) - phi (gap (k + 1)) :=
              le_trans (mul_nonneg
                (mul_nonneg hCoefficientPos.le hDerivPos.le) (sq_nonneg _)) hPhiDrop
            exact mul_nonneg (div_nonneg hBPos.le hCoefficientPos.le) hPhiDropNonneg
          have hSquareProduct : length (k + 1) ^ 2 ≤ length k * drop := by
            dsimp only [drop]
            calc
              length (k + 1) ^ 2 ≤
                  (B * length k *
                    (phi (gap k) - phi (gap (k + 1)))) / coefficient := by
                apply (le_div_iff₀ hCoefficientPos).2
                simpa only [mul_comm] using hScaledSquare
              _ = length k *
                  ((B / coefficient) *
                    (phi (gap k) - phi (gap (k + 1)))) := by ring
          have hTwoSquare : (2 * length (k + 1)) ^ 2 ≤
              (length k + drop) ^ 2 := by
            nlinarith [sq_nonneg (length k - drop)]
          have hTwoLength : 2 * length (k + 1) ≤ length k + drop :=
            (sq_le_sq₀ (mul_nonneg (by norm_num) (hLengthNonneg _))
              (add_nonneg (hLengthNonneg _) hDropNonneg)).1 hTwoSquare
          calc
            2 * length (k + 1) ≤ length k + drop := hTwoLength
            _ = length k + potential k - potential (k + 1) := by
              dsimp only [drop, potential]
              ring
    -- Shift beyond the eventual threshold; the scalar lemma then telescopes
    -- the finite sum of desingularized energy drops.
    have hEventualGood : ∀ᶠ k in atTop,
        (2 * length (k + 1) ≤
          length k + potential k - potential (k + 1)) ∧ gap k < eta :=
      hEventualRecurrence.and hGapLt
    obtain ⟨N, hTail⟩ := (eventually_atTop.1 hEventualGood)
    rw [← summable_nat_add_iff N]
    refine Real.summable_of_nonneg_of_two_mul_le_add_sub
      (V := fun k ↦ potential (k + N)) (L := 0) (C := 1) ?_ ?_ (by norm_num) ?_
    · intro k
      exact hLengthNonneg (k + N)
    · intro k
      have hGood := hTail (k + N) (by omega)
      have hGapMem : gap (k + N) ∈ Set.Ico 0 eta :=
        ⟨hGapNonneg (k + N), hGood.2⟩
      dsimp only [potential]
      exact mul_nonneg (div_nonneg hBPos.le hCoefficientPos.le)
        (hPhiSpec.1 hGapMem)
    · intro k
      have hGood := hTail (k + N) (by omega)
      have hRecurrence := hGood.1
      simp only [one_mul]
      rw [Nat.add_right_comm k 1 N, ← add_sub_assoc]
      exact hRecurrence
  -- The proved comparison helper converts the KL length series to the source series.
  apply summableStepAndMultiplierIncrement_of_summableTwoStep h params h_region run
  simpa only [length] using hSummableLength

/-- For a deterministic base run satisfying the region condition, compactness of
the deterministic sublevel and the gradient Kurdyka--Łojasiewicz property at
every lifted cluster point imply finite total length of the consecutive point
and multiplier increments. -/
theorem summable_pointIncrement_add_multiplierIncrement
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (Base.deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    Summable (fun k ↦
      ‖run.point (k + 1) - run.point k‖ +
        ‖run.multiplier (k + 1) - run.multiplier k‖) := by
  simpa [run.point_succ] using
    summable_step_add_multiplierIncrement h params h_region run h_compact h_KL

/-- For a deterministic base run satisfying the region condition, compactness of
the deterministic sublevel and the gradient Kurdyka--Łojasiewicz property at
every lifted cluster point imply convergence of the lifted iterates to a KKT
pair with zero stored step. -/
theorem exists_liftedKKTLimit
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (Base.deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    ∃ limit : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      KKT.IsPair f c limit.1 limit.2 ∧
        Tendsto run.liftedIterate atTop
          (𝓝 (liftedState limit.1 limit.2 0)) := by
  -- Split the finite-length result into summability of each nonnegative component.
  have hLength :=
    summable_step_add_multiplierIncrement h params h_region run h_compact h_KL
  have hStepNorm : Summable (fun k ↦ ‖run.step k‖) :=
    hLength.of_nonneg_of_le (fun k ↦ norm_nonneg (run.step k))
      (fun k ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hMultiplierIncrementNorm :
      Summable (fun k ↦ ‖run.multiplier (k + 1) - run.multiplier k‖) :=
    hLength.of_nonneg_of_le (fun k ↦ norm_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hPointDistance :
      Summable (fun k ↦ dist (run.point k) (run.point k.succ)) := by
    simpa only [dist_eq_norm, run.point_succ, sub_add_eq_sub_sub, sub_self,
      zero_sub, norm_neg] using hStepNorm
  have hMultiplierDistance :
      Summable (fun k ↦ dist (run.multiplier k) (run.multiplier k.succ)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hMultiplierIncrementNorm
  -- Completeness turns the two finite-length trajectories into convergent sequences.
  obtain ⟨xStar, hPoint⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hPointDistance)
  obtain ⟨multiplierStar, hMultiplier⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hMultiplierDistance)
  have hStep : Tendsto run.step atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hStepNorm.tendsto_atTop_zero
  have hPreviousStep : Tendsto (fun k ↦ run.step (k - 1)) atTop (𝓝 0) :=
    hStep.comp (tendsto_sub_atTop_nat 1)
  have hLifted : Tendsto run.liftedIterate atTop
      (𝓝 (liftedState xStar multiplierStar 0)) := by
    have hCoordinates := hPoint.prodMk_nhds (hMultiplier.prodMk_nhds hPreviousStep)
    have hAssembly : Continuous
        (fun z : EuclideanSpace ℝ (Fin n) ×
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
          liftedState z.1 z.2.1 z.2.2) := by
      exact (WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_fst.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp continuous_snd))
    have hAssembled :=
      (hAssembly.tendsto (xStar, multiplierStar, 0)).comp hCoordinates
    exact hAssembled.congr fun k ↦ by
      simp only [Function.comp_apply, liftedIterate_apply]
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
  -- The residual estimate and the vanishing steps force the aggregate KKT residual to zero.
  let comparison := residualComparisonConstant h params.delta params.beta params.rho
    params.multiplierBound
  have hStepNormZero : Tendsto (fun k ↦ ‖run.step k‖) atTop (𝓝 0) :=
    hStepNorm.tendsto_atTop_zero
  have hPreviousStepNormZero : Tendsto (fun k ↦ ‖run.step (k - 1)‖) atTop (𝓝 0) :=
    hStepNormZero.comp (tendsto_sub_atTop_nat 1)
  have hComparisonZero :
      Tendsto (fun k ↦ comparison *
        (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [pow_two, zero_mul, add_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ comparison) atTop (𝓝 comparison)).mul
        ((hStepNormZero.pow 2).add (hPreviousStepNormZero.pow 2))
  have hResidualSqBound : ∀ᶠ k in atTop,
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
        comparison * (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact baseResidual_sq_le h params h_region run k hk
  have hResidualSq :
      Tendsto (fun k ↦
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2)
        atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k ↦ sq_nonneg _) hResidualSqBound hComparisonZero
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
      exact hAtZero.congr fun k ↦ rfl
    exact hSqrt.congr fun k ↦ by
      apply Real.sqrt_sq
      rw [KKT.residual_def]
      exact Real.sqrt_nonneg _
  -- Continuity identifies the limiting residual, hence the limit is exactly KKT.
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
    exact hContinuous.congr fun k ↦ by
      simp only [Function.comp_apply]
  have hResidualZero : KKT.residual f c xStar multiplierStar = 0 :=
    tendsto_nhds_unique hResidualAtLimit hResidual
  have hKKT : KKT.IsPair f c xStar multiplierStar := by
    have hApproximate : KKT.IsApproximatePair f c 0 xStar multiplierStar :=
      KKT.IsApproximatePair.of_residual_le (by rw [hResidualZero]; exact le_rfl)
    apply (KKT.isPair_iff f c xStar multiplierStar).2
    constructor
    · exact norm_le_zero_iff.mp (by simpa using hApproximate.stationarity_le)
    · exact norm_le_zero_iff.mp (by simpa using hApproximate.feasibility_le)
  exact ⟨(xStar, multiplierStar), hKKT, hLifted⟩

/-- For a deterministic base run satisfying the region condition, compactness of
the deterministic sublevel and the gradient Kurdyka--Łojasiewicz property at
every lifted cluster point imply convergence of the whole point--multiplier
sequence to a KKT pair. -/
theorem exists_kktLimit
    (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (h_compact : IsCompact (Base.deterministicSublevel h params))
    (h_KL : KurdykaLojasiewicz.HasAtClusterPoints
      (liftedEnergy f c params.rho params.beta) atTop run.liftedIterate) :
    ∃ limit : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      KKT.IsPair f c limit.1 limit.2 ∧
        Tendsto (fun k ↦ (run.point k, run.multiplier k)) atTop (𝓝 limit) := by
  obtain ⟨limit, h_limit, h_lifted⟩ :=
    exists_liftedKKTLimit h params h_region run h_compact h_KL
  exact ⟨limit, h_limit,
    tendsto_pair_of_tendsto_liftedIterate run limit.1 limit.2 h_lifted⟩

end LALM.Run

end
