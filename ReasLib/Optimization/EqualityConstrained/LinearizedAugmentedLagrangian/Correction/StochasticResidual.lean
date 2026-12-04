/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionPathEnergy
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticMultiplierBounds
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Residual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionDescent
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionStochasticSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic KKT residual bounds for corrected LALM

On a bounded admissible path, model optimality bounds stationarity at the
successor by a multiple of the current base step norm plus the gradient
estimation error. The multiplier update expresses squared feasibility in terms
of the squared multiplier increment and the penalty.

At positive transition indices, the squared KKT residual is bounded by a
nonnegative comparison constant times the sum of the squared base steps and
squared estimation errors from the current and preceding transitions.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace StochasticRun

open SPIDER.Correction

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

/-- Stochastic model optimality rewrites corrected
next-iterate stationarity as a deterministic comparison core minus estimator error. -/
private lemma stochasticStationarityIdentity
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    KKT.stationarity f c (run.point (k + 1) ω)
        (run.multiplier (k + 1) ω) =
      ((-(params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)) - run.gradientError k ω := by
  -- Normalize model optimality and the corrected multiplier update exactly once.
  have hminimizes :
      IsMinOn (LALM.stepModelWithGradient c
        (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
        params.rho params.beta (run.point k ω) (run.multiplier k ω))
        Set.univ (run.baseStep k ω) :=
    run.minimizes_baseStep k ω
  have hperturbedRaw :
      SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω +
        EqualityConstrained.constraintGradient c
          (run.point k ω) (nextMultiplier c params.rho (run.point k ω)
            (run.multiplier k ω) (run.baseStep k ω)) +
          (params.beta : ℝ) • run.baseStep k ω =
        (params.rho : ℝ) • EqualityConstrained.constraintGradient c
          (run.point k ω) (error c (run.point k ω) (run.baseStep k ω)) :=
    perturbedMultiplierIdentityWithGradient
      (SPIDER.estimate h.gradientBound oracle run.point run.sample Q B b k ω)
      params.rho params.beta
      (run.point k ω) (run.multiplier k ω) (run.baseStep k ω) hminimizes
  have hperturbed :
      run.gradientEstimate k ω + EqualityConstrained.constraintGradient c
          (run.point k ω) (nextMultiplier c params.rho (run.point k ω)
            (run.multiplier k ω) (run.baseStep k ω)) +
          (params.beta : ℝ) • run.baseStep k ω =
        (params.rho : ℝ) • EqualityConstrained.constraintGradient c
          (run.point k ω) (error c (run.point k ω) (run.baseStep k ω)) := by
    rw [run.gradientEstimate_apply]
    exact hperturbedRaw
  rw [← run.multiplier_succ k ω] at hperturbed
  rw [KKT.stationarity_def, run.gradientError_apply]
  simp only [sub_apply]
  linear_combination (norm := module) hperturbed

/-- Corrected stochastic stationarity at the next
iterate is controlled by the current base step and estimator error. -/
private lemma normStationaritySucc_le
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} {ω : Ω} (bounds : run.BoundedAdmissiblePath N ω)
    (hk : k < N) :
    ‖KKT.stationarity f c (run.point (k + 1) ω)
        (run.multiplier (k + 1) ω)‖ ≤
      primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.baseStep k ω‖ +
        ‖run.gradientError k ω‖ := by
  -- Extract the corrected transition and endpoint bounds from the fixed path.
  have hadm := bounds.admissible k hk
  have hxCurrent :=
    base_mem_region h (run.point k ω) (run.baseStep k ω) hadm
  have hxNext := nextPoint_mem_region h (run.point k ω) (run.baseStep k ω) hadm
  rw [← run.point_succ k ω] at hxNext
  have hstep := bounds.baseStep_le k hk
  have hmultiplierIndex : k + 1 ≤ N := by omega
  have hmultiplier := bounds.multiplier_le (k + 1) hmultiplierIndex
  have herror := normScaledConstraintGradientError_le_mul_norm h params
    (run.point k ω) (run.baseStep k ω) hadm hstep
  -- Model optimality supplies the normalized comparison identity.
  have hstationarityIdentity := stochasticStationarityIdentity run k ω
  -- Corrected displacement replaces the exact point-plus-step identity.
  have hpointDisplacement :
      ‖run.point (k + 1) ω - run.point k ω‖ ≤
        displacementFactor h params.delta * ‖run.baseStep k ω‖ := by
    have hdisplacement := displacement_le h params.delta (run.point k ω)
      (run.baseStep k ω) hadm hstep
    rw [← run.point_succ k ω] at hdisplacement
    exact hdisplacement
  have hgradientDifference :
      ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ ≤
        h.gradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k ω‖ := by
    calc
      ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ =
          dist (gradient f (run.point (k + 1) ω))
            (gradient f (run.point k ω)) := (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz *
          dist (run.point (k + 1) ω) (run.point k ω) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k + 1) ω) hxNext (run.point k ω) hxCurrent
      _ = h.gradientLipschitz *
          ‖run.point (k + 1) ω - run.point k ω‖ := by rw [dist_eq_norm]
      _ ≤ h.gradientLipschitz *
          (displacementFactor h params.delta * ‖run.baseStep k ω‖) :=
        mul_le_mul_of_nonneg_left hpointDisplacement (NNReal.coe_nonneg _)
      _ = h.gradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k ω‖ := by ring
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ ≤
        h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k ω‖ := by
    calc
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ =
          dist (EqualityConstrained.constraintGradient c (run.point (k + 1) ω))
            (EqualityConstrained.constraintGradient c (run.point k ω)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.constraintGradientLipschitz *
          dist (run.point (k + 1) ω) (run.point k ω) :=
        h.lipschitzOn_constraintGradient.dist_le_mul
          (run.point (k + 1) ω) hxNext (run.point k ω) hxCurrent
      _ = h.constraintGradientLipschitz *
          ‖run.point (k + 1) ω - run.point k ω‖ := by rw [dist_eq_norm]
      _ ≤ h.constraintGradientLipschitz *
          (displacementFactor h params.delta * ‖run.baseStep k ω‖) :=
        mul_le_mul_of_nonneg_left hpointDisplacement (NNReal.coe_nonneg _)
      _ = h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k ω‖ := by ring
  have hdisplacementFactorNonneg :
      0 ≤ displacementFactor h params.delta := by
    rw [displacementFactor_def, stepConstant_def]
    positivity
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖run.baseStep k ω‖ := by
    calc
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
          ‖EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω)‖ *
              ‖run.multiplier (k + 1) ω‖ :=
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)).le_opNorm
            (run.multiplier (k + 1) ω)
      _ ≤ (h.constraintGradientLipschitz * displacementFactor h params.delta *
          ‖run.baseStep k ω‖) * params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg
            (mul_nonneg (NNReal.coe_nonneg _) hdisplacementFactorNonneg)
            (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          displacementFactor h params.delta * ‖run.baseStep k ω‖ := by ring
  have hproximalError :
      ‖-(params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))‖ ≤
        primalConstant h params.delta params.beta params.rho *
          ‖run.baseStep k ω‖ := by
    calc
      ‖-(params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))‖ ≤
          ‖-(params.beta : ℝ) • run.baseStep k ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))‖ :=
        norm_add_le _ _
      _ = params.beta * ‖run.baseStep k ω‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos params.spec.1.2.1]
      _ ≤ params.beta * ‖run.baseStep k ω‖ +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            params.delta * ‖run.baseStep k ω‖ := add_le_add_right herror _
      _ = primalConstant h params.delta params.beta params.rho *
          ‖run.baseStep k ω‖ := by
        rw [primalConstant_def]
        ring
  -- Collect the deterministic comparison before adding the estimator error once.
  have hdeterministic :
      ‖(-(params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
        primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.baseStep k ω‖ := by
    calc
      ‖(-(params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
          ‖-(params.beta : ℝ) • run.baseStep k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))‖ +
          ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ +
          ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)‖ := by
        calc
          _ ≤ ‖(-(params.beta : ℝ) • run.baseStep k ω +
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                  (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))) +
              (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω))‖ +
              ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
                EqualityConstrained.constraintGradient c (run.point k ω))
                  (run.multiplier (k + 1) ω)‖ := norm_add_le _ _
          _ ≤ (‖-(params.beta : ℝ) • run.baseStep k ω +
                (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                  (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))‖ +
              ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖) +
              ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
                EqualityConstrained.constraintGradient c (run.point k ω))
                  (run.multiplier (k + 1) ω)‖ :=
            add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ primalConstant h params.delta params.beta params.rho *
            ‖run.baseStep k ω‖ +
          h.gradientLipschitz * displacementFactor h params.delta *
            ‖run.baseStep k ω‖ +
          h.constraintGradientLipschitz * params.multiplierBound *
            displacementFactor h params.delta * ‖run.baseStep k ω‖ :=
        add_le_add (add_le_add hproximalError hgradientDifference) hoperatorApplied
      _ = primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.baseStep k ω‖ := by
        rw [primalComparisonConstant_def]
        ring
  rw [hstationarityIdentity]
  calc
    ‖((-(params.beta : ℝ) • run.baseStep k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)) - run.gradientError k ω‖ ≤
        ‖(-(params.beta : ℝ) • run.baseStep k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (error c (run.point k ω) (run.baseStep k ω))) +
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)‖ + ‖run.gradientError k ω‖ :=
      norm_sub_le _ _
    _ ≤ primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound * ‖run.baseStep k ω‖ +
          ‖run.gradientError k ω‖ :=
      add_le_add hdeterministic (le_refl _)

/-- The corrected stochastic multiplier update
identifies squared feasibility with the scaled multiplier increment. -/
private lemma stochasticConstraintNormSq_eq_multiplierIncrementNormSqDiv
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    ‖c (run.point (k + 1) ω)‖ ^ 2 =
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 /
        (params.rho : ℝ) ^ 2 := by
  -- Normalize the corrected-point multiplier update and cancel its positive square.
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hupdate :
      run.multiplier (k + 1) ω = run.multiplier k ω +
        (params.rho : ℝ) • c (run.point (k + 1) ω) := by
    rw [run.multiplier_succ, nextMultiplier_def, ← run.point_succ]
  rw [hupdate, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hrho]
  field_simp [hrho.ne']

/-- Every positive corrected stochastic transition
has squared KKT residual controlled by adjacent base steps and estimator errors. -/
theorem stochasticResidual_sq_le
    {Q B b : ℕ+}
    (run : StochasticRun h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} {ω : Ω} (bounds : run.BoundedAdmissiblePath N ω)
    (hk_pos : 1 ≤ k) (hk : k < N) :
    KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 ≤
      stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- Square stationarity and separate the current base step from estimator error.
  have hstationarity := normStationaritySucc_le run bounds hk
  have hcomparisonNonneg :
      0 ≤ primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [primalComparisonConstant_def, primalConstant_def,
      displacementFactor_def, stepConstant_def, errorFactor_def, errorConstant_def]
    positivity
  have hstationarityRightNonneg :
      0 ≤ primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.baseStep k ω‖ +
        ‖run.gradientError k ω‖ :=
    add_nonneg (mul_nonneg hcomparisonNonneg (norm_nonneg _)) (norm_nonneg _)
  have hstationaritySquared :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        (primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.baseStep k ω‖ +
          ‖run.gradientError k ω‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hstationarityRightNonneg).2 hstationarity
  have hstationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        2 * primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 * ‖run.baseStep k ω‖ ^ 2 +
          2 * ‖run.gradientError k ω‖ ^ 2 := by
    calc
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
          (primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.baseStep k ω‖ +
            ‖run.gradientError k ω‖) ^ 2 := hstationaritySquared
      _ ≤ 2 *
          (primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.baseStep k ω‖) ^ 2 +
            2 * ‖run.gradientError k ω‖ ^ 2 := by
        nlinarith [sq_nonneg
          (primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.baseStep k ω‖ -
            ‖run.gradientError k ω‖)]
      _ = 2 * primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 * ‖run.baseStep k ω‖ ^ 2 +
        2 * ‖run.gradientError k ω‖ ^ 2 := by ring
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hstationarityExpanded :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        2 * primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 *
          (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
        2 * (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
          2 * primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 * ‖run.baseStep k ω‖ ^ 2 +
            2 * ‖run.gradientError k ω‖ ^ 2 := hstationaritySquare
      _ ≤ 2 * primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 *
            (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
          2 * (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
        have hstepCoefficientNonneg :
            0 ≤ 2 * primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 := mul_nonneg htwo (sq_nonneg _)
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) hstepCoefficientNonneg)
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) htwo)
  -- Transport the multiplier-increment estimate to feasibility.
  have hmultiplier := bounds.norm_multiplier_succ_sub_sq_le hk_pos hk
  have hfeasibility :
      ‖c (run.point (k + 1) ω)‖ ^ 2 ≤
        multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 *
          (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
        LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖c (run.point (k + 1) ω)‖ ^ 2 =
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 /
            (params.rho : ℝ) ^ 2 :=
        stochasticConstraintNormSq_eq_multiplierIncrementNormSqDiv run k ω
      _ ≤ (multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound *
            (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
          LALM.multiplierErrorConstant h *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2)) /
            (params.rho : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmultiplier (sq_nonneg _)
      _ = multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2 *
            (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
          LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  -- Each grouped coefficient is below the corresponding branch of the maximum.
  have hprimalCoefficient :
      2 * primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 +
          multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 ≤
        stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound := by
    rw [stochasticResidualConstant_def]
    exact le_max_left _ _
  have herrorCoefficient :
      2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 ≤
        stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound := by
    rw [stochasticResidualConstant_def]
    exact le_max_right _ _
  have hstepSumNonneg :
      0 ≤ ‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have herrorSumNonneg :
      0 ≤ ‖run.gradientError k ω‖ ^ 2 +
        ‖run.gradientError (k - 1) ω‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 =
        ‖KKT.stationarity f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω)‖ ^ 2 +
          ‖c (run.point (k + 1) ω)‖ ^ 2 := by
      rw [KKT.residual_def,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ (2 * primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 +
            multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2) *
          (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
        (2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
      calc
        ‖KKT.stationarity f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω)‖ ^ 2 +
            ‖c (run.point (k + 1) ω)‖ ^ 2 ≤
            (2 * primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2 *
              (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
            2 * (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2)) +
            (multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2 *
              (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
            LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) :=
          add_le_add hstationarityExpanded hfeasibility
        _ = (2 * primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2 +
              multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2) *
            (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
          (2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
    _ ≤ stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2) +
      stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hprimalCoefficient hstepSumNonneg)
        (mul_le_mul_of_nonneg_right herrorCoefficient herrorSumNonneg)
    _ = stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.baseStep k ω‖ ^ 2 + ‖run.baseStep (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring

/-- The corrected stochastic residual comparison
constant is nonnegative under the positive algorithm parameters. -/
theorem stochasticResidualConstant_nonneg
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀) :
    0 ≤ stochasticResidualConstant h params.delta params.beta params.rho
      params.multiplierBound := by
  -- The second branch of the defining maximum is visibly nonnegative.
  rw [stochasticResidualConstant_def]
  have hmultiplierError : 0 ≤ LALM.multiplierErrorConstant h := by
    rw [LALM.multiplierErrorConstant_def]
    positivity
  have hsecond :
      0 ≤ 2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 := by
    positivity
  exact hsecond.trans (le_max_right _ _)

end StochasticRun

end LALM.Correction

end
