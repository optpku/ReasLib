/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionMultiplierBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Residual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic KKT residual bounds for corrected LALM

On an admissible prefix, perturbed stationarity and the corrected displacement
bound the stationarity norm at a successor by a constant times the current
base step norm. Squared feasibility equals the squared multiplier increment
divided by the squared penalty parameter.

For any transition with a predecessor, these estimates bound the squared KKT
residual at the successor by a constant times the sum of the squared norms of
the current and preceding base steps.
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

/-- A bounded admissible corrected base step controls
the penalty-scaled constraint-gradient image of its nonlinear error. -/
private lemma normStationarityError_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hadm : IsAdmissible h (run.point k) (run.baseStep k))
    (hstep : ‖run.baseStep k‖ ≤ params.delta) :
    ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
        (error c (run.point k) (run.baseStep k))‖ ≤
      params.rho * h.constraintGradientBound * errorFactor h params.delta *
        params.delta * ‖run.baseStep k‖ := by
  -- First pass through the operator norm and the corrected quadratic error estimate.
  have hx := base_mem_region h (run.point k) (run.baseStep k) hadm
  have hoperator := h.norm_constraintGradient_le (run.point k) hx
  have herror := norm_error_le_factor h params.delta
    (run.point k) (run.baseStep k) hadm hstep
  have happlication :
      ‖EqualityConstrained.constraintGradient c (run.point k)
          (error c (run.point k) (run.baseStep k))‖ ≤
        h.constraintGradientBound *
          ‖error c (run.point k) (run.baseStep k)‖ :=
    (EqualityConstrained.constraintGradient c (run.point k)).le_opNorm
      (error c (run.point k) (run.baseStep k)) |>.trans
        (mul_le_mul_of_nonneg_right hoperator (norm_nonneg _))
  have herrorApplied :
      ‖EqualityConstrained.constraintGradient c (run.point k)
          (error c (run.point k) (run.baseStep k))‖ ≤
        h.constraintGradientBound *
          (errorFactor h params.delta * ‖run.baseStep k‖ ^ 2) :=
    happlication.trans
      (mul_le_mul_of_nonneg_left herror (NNReal.coe_nonneg h.constraintGradientBound))
  have hstepProduct :
      ‖run.baseStep k‖ * ‖run.baseStep k‖ ≤
        params.delta * ‖run.baseStep k‖ :=
    mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  have hcoefficientNonneg :
      0 ≤ (params.rho : ℝ) * h.constraintGradientBound *
        errorFactor h params.delta := by
    rw [errorFactor_def, errorConstant_def]
    positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
  calc
    params.rho * ‖EqualityConstrained.constraintGradient c (run.point k)
        (error c (run.point k) (run.baseStep k))‖ ≤
        params.rho * (h.constraintGradientBound *
          (errorFactor h params.delta * ‖run.baseStep k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left herrorApplied run.rho_pos.le
    _ = (params.rho * h.constraintGradientBound * errorFactor h params.delta) *
        (‖run.baseStep k‖ * ‖run.baseStep k‖) := by ring
    _ ≤ (params.rho * h.constraintGradientBound * errorFactor h params.delta) *
        (params.delta * ‖run.baseStep k‖) :=
      mul_le_mul_of_nonneg_left hstepProduct hcoefficientNonneg
    _ = params.rho * h.constraintGradientBound * errorFactor h params.delta *
        params.delta * ‖run.baseStep k‖ := by ring

/-- Corrected perturbed stationarity and displacement
bound stationarity at the next iterate by the corrected primal comparison constant. -/
private lemma normStationarityPointSucc_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix h N) (hk : k < N) :
    ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ≤
      primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound * ‖run.baseStep k‖ := by
  -- Extract the corrected transition, endpoint regularity, and prefix bounds.
  have hadm := (run.isAdmissiblePrefix_iff h N).1 h_admissible k hk
  have hxCurrent := base_mem_region h (run.point k) (run.baseStep k) hadm
  have hxNext := nextPoint_mem_region h (run.point k) (run.baseStep k) hadm
  rw [← run.point_succ k] at hxNext
  have hstep := run.norm_baseStep_le h params h_admissible hk
  have hmultiplier :=
    run.norm_multiplier_le h params h_admissible (show k + 1 ≤ N by omega)
  have herror := normStationarityError_le h params run k hadm hstep
  -- Rearrange base-model stationarity into the three next-iterate error terms.
  have hperturbed := perturbedMultiplierIdentity f c params.rho params.beta
    (run.point k) (run.multiplier k) (run.baseStep k) (run.minimizes_baseStep k)
  rw [← run.multiplier_succ k] at hperturbed
  have hstationarityIdentity :
      KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1)) =
        (-(params.beta : ℝ) • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))) +
        (gradient f (run.point (k + 1)) - gradient f (run.point k)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1)) := by
    rw [KKT.stationarity_def]
    simp only [sub_apply]
    linear_combination (norm := module) hperturbed
  -- The corrected displacement factor replaces the exact point-step identity.
  have hpointDisplacement :
      ‖run.point (k + 1) - run.point k‖ ≤
        displacementFactor h params.delta * ‖run.baseStep k‖ := by
    have hdisplacement := displacement_le h params.delta (run.point k)
      (run.baseStep k) hadm hstep
    rw [← run.point_succ k] at hdisplacement
    exact hdisplacement
  have hgradientDifference :
      ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖ ≤
        h.gradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k‖ := by
    calc
      ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖ =
          dist (gradient f (run.point (k + 1))) (gradient f (run.point k)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz * dist (run.point (k + 1)) (run.point k) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k + 1)) hxNext (run.point k) hxCurrent
      _ = h.gradientLipschitz * ‖run.point (k + 1) - run.point k‖ := by
        rw [dist_eq_norm]
      _ ≤ h.gradientLipschitz *
          (displacementFactor h params.delta * ‖run.baseStep k‖) :=
        mul_le_mul_of_nonneg_left hpointDisplacement (NNReal.coe_nonneg _)
      _ = h.gradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k‖ := by ring
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k)‖ ≤
        h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k‖ := by
    calc
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k)‖ =
          dist (EqualityConstrained.constraintGradient c (run.point (k + 1)))
            (EqualityConstrained.constraintGradient c (run.point k)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.constraintGradientLipschitz *
          dist (run.point (k + 1)) (run.point k) :=
        h.lipschitzOn_constraintGradient.dist_le_mul
          (run.point (k + 1)) hxNext (run.point k) hxCurrent
      _ = h.constraintGradientLipschitz *
          ‖run.point (k + 1) - run.point k‖ := by
        rw [dist_eq_norm]
      _ ≤ h.constraintGradientLipschitz *
          (displacementFactor h params.delta * ‖run.baseStep k‖) :=
        mul_le_mul_of_nonneg_left hpointDisplacement (NNReal.coe_nonneg _)
      _ = h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k‖ := by ring
  have hdisplacementFactorNonneg :
      0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖run.baseStep k‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ ≤
          ‖EqualityConstrained.constraintGradient c (run.point (k + 1)) -
            EqualityConstrained.constraintGradient c (run.point k)‖ *
              ‖run.multiplier (k + 1)‖ :=
        (EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k)).le_opNorm
            (run.multiplier (k + 1))
      _ ≤ (h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k‖) * params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg
            (mul_nonneg (NNReal.coe_nonneg _) hdisplacementFactorNonneg)
            (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖run.baseStep k‖ := by ring
  have hproximalError :
      ‖-(params.beta : ℝ) • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))‖ ≤
        primalConstant h params.delta params.beta params.rho *
          ‖run.baseStep k‖ := by
    calc
      ‖-(params.beta : ℝ) • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))‖ ≤
          ‖-(params.beta : ℝ) • run.baseStep k‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
              (error c (run.point k) (run.baseStep k))‖ := norm_add_le _ _
      _ = params.beta * ‖run.baseStep k‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos run.beta_pos]
      _ ≤ params.beta * ‖run.baseStep k‖ +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            params.delta * ‖run.baseStep k‖ := add_le_add_right herror _
      _ = primalConstant h params.delta params.beta params.rho *
          ‖run.baseStep k‖ := by
        rw [primalConstant_def]
        ring
  -- Add the three termwise estimates and collect the corrected comparison constant.
  rw [hstationarityIdentity]
  calc
    ‖(-(params.beta : ℝ) • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))) +
        (gradient f (run.point (k + 1)) - gradient f (run.point k)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ ≤
        ‖-(params.beta : ℝ) • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))‖ +
        ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖ +
        ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ := by
      calc
        _ ≤ ‖(-(params.beta : ℝ) • run.baseStep k +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
                (error c (run.point k) (run.baseStep k))) +
              (gradient f (run.point (k + 1)) - gradient f (run.point k))‖ +
            ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
              EqualityConstrained.constraintGradient c (run.point k))
                (run.multiplier (k + 1))‖ := norm_add_le _ _
        _ ≤ (‖-(params.beta : ℝ) • run.baseStep k +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
                (error c (run.point k) (run.baseStep k))‖ +
              ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖) +
            ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
              EqualityConstrained.constraintGradient c (run.point k))
                (run.multiplier (k + 1))‖ :=
          add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ primalConstant h params.delta params.beta params.rho * ‖run.baseStep k‖ +
        h.gradientLipschitz * displacementFactor h params.delta * ‖run.baseStep k‖ +
        h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖run.baseStep k‖ :=
      add_le_add (add_le_add hproximalError hgradientDifference) hoperatorApplied
    _ = primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound * ‖run.baseStep k‖ := by
      rw [primalComparisonConstant_def]
      ring

/-- The corrected multiplier update identifies squared
feasibility with the penalty-scaled squared multiplier increment. -/
private lemma constraintNormSq_eq_multiplierIncrementNormSqDiv
    {ρ β : ℝ} (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    ‖c (run.point (k + 1))‖ ^ 2 =
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / ρ ^ 2 := by
  -- Normalize the corrected-point multiplier update and cancel the positive penalty.
  rw [run.multiplier_succ_eq_add, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos run.rho_pos]
  field_simp [ne_of_gt run.rho_pos]

/-- Every positive transition in an admissible corrected
prefix has squared KKT residual controlled by two adjacent base-step squares. -/
theorem residual_sq_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix h N)
    (hk_pos : 1 ≤ k) (hk : k < N) :
    KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
      Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
        (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
  -- Square the stationarity estimate and enlarge it by the preceding-step square.
  have hstationarity := normStationarityPointSucc_le h params run h_admissible hk
  have hcomparisonNonneg :
      0 ≤ primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [primalComparisonConstant_def, primalConstant_def, displacementFactor_def,
      stepConstant_def, errorFactor_def, errorConstant_def]
    positivity
  have hstationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 ≤
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 * ‖run.baseStep k‖ ^ 2 := by
    have hsquared :=
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hcomparisonNonneg (norm_nonneg _))).2 hstationarity
    simpa only [mul_pow] using hsquared
  have hstationarityExpanded :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 ≤
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) :=
    hstationaritySquare.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  -- Transport feasibility through the corrected multiplier update and multiplier estimate.
  have hmultiplier :=
    run.norm_multiplier_succ_sub_sq_le h params h_admissible hk_pos hk
  have hfeasibility :
      ‖c (run.point (k + 1))‖ ^ 2 ≤
        multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho ^ 2 *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
    calc
      ‖c (run.point (k + 1))‖ ^ 2 =
          ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / params.rho ^ 2 :=
        constraintNormSq_eq_multiplierIncrementNormSqDiv run k
      _ ≤ (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2)) /
            params.rho ^ 2 :=
        div_le_div_of_nonneg_right hmultiplier (sq_nonneg _)
      _ = multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho ^ 2 *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by ring
  -- Expose the aggregate residual, add both component estimates, and factor.
  calc
    KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 =
        ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 +
          ‖c (run.point (k + 1))‖ ^ 2 := by
      rw [KKT.residual_def,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) +
        multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / params.rho ^ 2 *
          (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) :=
      add_le_add hstationarityExpanded hfeasibility
    _ = Residual.comparisonConstant
          (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound)
          (multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound) params.rho *
        (‖run.baseStep k‖ ^ 2 + ‖run.baseStep (k - 1)‖ ^ 2) := by
      rw [Residual.comparisonConstant_def]
      ring

end Run

end LALM.Correction

end
