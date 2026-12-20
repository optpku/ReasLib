/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StochasticLyapunov
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.ComparisonConstants
public import ReasLib.Optimization.EqualityConstrained.KKT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKT residual comparison for stochastic linearized augmented Lagrangian runs

The stochastic model optimality equation bounds stationarity at the next
iterate by the current primal step and projected-gradient error. The
multiplier update expresses the feasibility norm as the multiplier increment
norm divided by the penalty. Together these estimates bound the squared KKT
residual at iteration `k + 1` by a constant times the squared primal steps and
gradient errors at `k` and `k - 1`.

The comparison holds under fixed-path segment, step, and multiplier bounds,
and holds almost surely on an almost-surely admissible prefix.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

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

/-- Stochastic stationarity at the next iterate is
controlled by the current step and projected-gradient error. -/
private lemma normStationaritySucc_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk : k < N) (ω : Ω) :
    ‖KKT.stationarity f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω)‖ ≤
      Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ +
        ‖run.gradientError k ω‖ := by
  -- Extract the segment endpoints and the simultaneous step/multiplier invariant.
  have hsegments := (run.isAdmissiblePrefix_iff N).1 h_admissible
  have hsegment := hsegments k hk ω
  have hxCurrent : run.point k ω ∈ h.region :=
    hsegment (left_mem_segment ℝ _ _)
  have hxNext : run.point (k + 1) ω ∈ h.region :=
    hsegment (right_mem_segment ℝ _ _)
  have hbounds := admissiblePrefix_bounds run N h_admissible
  have hstep := hbounds.1 k hk ω
  have hmultiplier := hbounds.2 (k + 1) (show k + 1 ≤ N by omega) ω
  have herror := norm_scaledConstraintGradientError_le run k ω hsegment hstep
  -- Model optimality gives stationarity up to smooth variation and estimator error.
  have hstationarityIdentity :
      KKT.stationarity f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) =
        ((-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)) +
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)) - run.gradientError k ω := by
    rw [KKT.stationarity_def, run.gradientError_apply]
    simp only [sub_apply]
    have hperturbed := perturbedMultiplierIdentity run k ω
    rw [Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta] at hperturbed
    linear_combination (norm := module) hperturbed
  -- The point update turns both Lipschitz distances into the current step norm.
  have hpointDistance :
      dist (run.point (k + 1) ω) (run.point k ω) = ‖run.step k ω‖ := by
    rw [run.point_succ, dist_eq_norm, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ ≤
        h.gradientLipschitz * ‖run.step k ω‖ := by
    calc
      ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ =
          dist (gradient f (run.point (k + 1) ω))
            (gradient f (run.point k ω)) := (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz *
          dist (run.point (k + 1) ω) (run.point k ω) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k + 1) ω) hxNext (run.point k ω) hxCurrent
      _ = h.gradientLipschitz * ‖run.step k ω‖ := by rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ ≤
        h.constraintGradientLipschitz * ‖run.step k ω‖ := by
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
      _ = h.constraintGradientLipschitz * ‖run.step k ω‖ := by
        rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step k ω‖ := by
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
      _ ≤ (h.constraintGradientLipschitz * ‖run.step k ω‖) *
          params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step k ω‖ := by ring
  have hβ : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hproximalError :
      ‖-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ ≤
        Uncorrected.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ := by
    calc
      ‖-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ := norm_add_le _ _
      _ = (params.beta : ℝ) * ‖run.step k ω‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ]
      _ ≤ (params.beta : ℝ) * ‖run.step k ω‖ +
          (params.rho : ℝ) * h.constraintGradientBound * linearizationConstant h *
            params.delta * ‖run.step k ω‖ := add_le_add_right herror _
      _ = Uncorrected.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ := by
        rw [Uncorrected.primalConstant]
        ring
  -- Collect the three deterministic terms, then add the estimator error once.
  have hdeterministic :
      ‖(-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
        Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ := by
    calc
      ‖(-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ +
          ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ +
          ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)‖ := by
        have hfirst := norm_add_le
          (-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω))
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω))
        have hsecond := norm_add_le
          ((-(params.beta : ℝ) • run.step k ω +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                (run.point k ω) (constraintLinearizationError run k ω)) +
            (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)))
          ((EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω))
        linarith
      _ ≤ Uncorrected.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ + h.gradientLipschitz * ‖run.step k ω‖ +
          h.constraintGradientLipschitz * params.multiplierBound *
            ‖run.step k ω‖ :=
        add_le_add (add_le_add hproximalError hgradientDifference) hoperatorApplied
      _ = Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ := by
        rw [Uncorrected.primalComparisonConstant]
        ring
  rw [hstationarityIdentity]
  calc
    ‖((-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)) - run.gradientError k ω‖ ≤
        ‖(-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)) +
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)‖ + ‖run.gradientError k ω‖ :=
      norm_sub_le _ _
    _ ≤ Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound * ‖run.step k ω‖ + ‖run.gradientError k ω‖ :=
      add_le_add hdeterministic (le_refl _)

/-- The multiplier update identifies squared feasibility
with the penalty-scaled squared multiplier increment. -/
private lemma constraintNormSq_eq_multiplierIncrementNormSqDiv
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω) :
    ‖c (run.point (k + 1) ω)‖ ^ 2 =
      ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 /
        (params.rho : ℝ) ^ 2 := by
  -- Normalize the update with an explicit real scalar, then cancel its positive square.
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  have hupdate :
      run.multiplier (k + 1) ω = run.multiplier k ω +
        (params.rho : ℝ) • c (run.point (k + 1) ω) :=
    by
      simpa only [Base.positivePenaltyParameters_rho] using run.multiplier_succ k ω
  rw [hupdate, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  field_simp [hρ.ne']

/-- On a pathwise admissible stochastic prefix of length `N`, the squared KKT
residual at iteration `k + 1`, for `1 ≤ k < N`, is bounded by the stochastic
residual constant times the sum of the squared step and projected-gradient
error norms at `k` and `k - 1`. -/
theorem residual_sq_le_of_isAdmissiblePrefix
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) (ω : Ω) :
    KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 ≤
      stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 + ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- Square the stochastic stationarity estimate and separate step and error terms.
  have hstationarity := normStationaritySucc_le run h_admissible hk ω
  have hcomparisonNonneg :
      0 ≤ Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [Uncorrected.primalComparisonConstant, Uncorrected.primalConstant]
    positivity
  have hstationarityRightNonneg :
      0 ≤ Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ +
        ‖run.gradientError k ω‖ := by
    exact add_nonneg
      (mul_nonneg hcomparisonNonneg (norm_nonneg _)) (norm_nonneg _)
  have hstationaritySquared :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        (Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step k ω‖ +
          ‖run.gradientError k ω‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hstationarityRightNonneg).2 hstationarity
  have hstationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 * ‖run.step k ω‖ ^ 2 +
          2 * ‖run.gradientError k ω‖ ^ 2 := by
    calc
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
          (Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.step k ω‖ +
            ‖run.gradientError k ω‖) ^ 2 := hstationaritySquared
      _ ≤ 2 *
          (Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.step k ω‖) ^ 2 +
            2 * ‖run.gradientError k ω‖ ^ 2 := by
        nlinarith [sq_nonneg
          (Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.step k ω‖ -
            ‖run.gradientError k ω‖)]
      _ = 2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 * ‖run.step k ω‖ ^ 2 +
        2 * ‖run.gradientError k ω‖ ^ 2 := by ring
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hstationarityExpanded :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        2 * (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
          2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 * ‖run.step k ω‖ ^ 2 +
            2 * ‖run.gradientError k ω‖ ^ 2 := hstationaritySquare
      _ ≤ 2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          2 * (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
        have hstepCoefficientNonneg :
            0 ≤ 2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 :=
          mul_nonneg htwo (sq_nonneg _)
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) hstepCoefficientNonneg)
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) htwo)
  -- The multiplier update transports the earlier increment estimate to feasibility.
  have hmultiplier := norm_multiplier_increment_sq_le run h_admissible hk_pos hk ω
  have hfeasibility :
      ‖c (run.point (k + 1) ω)‖ ^ 2 ≤
        Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖c (run.point (k + 1) ω)‖ ^ 2 =
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 /
            (params.rho : ℝ) ^ 2 :=
        constraintNormSq_eq_multiplierIncrementNormSqDiv run k ω
      _ ≤ (Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          multiplierErrorConstant h *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2)) /
            (params.rho : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by
          simpa only [_root_.LALM.multiplierPrimalConstant_def, _root_.LALM.primalComparisonConstant_def,
            _root_.LALM.primalConstant_def, Uncorrected.multiplierPrimalConstant,
            Uncorrected.primalComparisonConstant, Uncorrected.primalConstant] using hmultiplier)
          (sq_nonneg _)
      _ = Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2 *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  -- Each grouped coefficient is dominated by the defining residual maximum.
  have hprimalCoefficient :
      2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 +
          Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 ≤
        stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound := by
    rw [stochasticResidualConstant_def]
    exact le_max_left _ _
  have herrorCoefficient :
      2 + multiplierErrorConstant h / (params.rho : ℝ) ^ 2 ≤
        stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound := by
    rw [stochasticResidualConstant_def]
    exact le_max_right _ _
  have hstepSumNonneg :
      0 ≤ ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 :=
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
    _ ≤ (2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 +
            Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (2 + multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
      calc
        ‖KKT.stationarity f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω)‖ ^ 2 +
            ‖c (run.point (k + 1) ω)‖ ^ 2 ≤
            (2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2 *
              (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
            2 * (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2)) +
            (Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2 *
              (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
            multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) :=
          add_le_add hstationarityExpanded hfeasibility
        _ = (2 * Uncorrected.primalComparisonConstant h params.delta params.beta params.rho
                params.multiplierBound ^ 2 +
              Uncorrected.multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (2 + multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
    _ ≤ stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
      stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hprimalCoefficient hstepSumNonneg)
        (mul_le_mul_of_nonneg_right herrorCoefficient herrorSumNonneg)
    _ = stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring

/-- On an almost-surely admissible stochastic prefix of length `N`, for
`1 ≤ k < N` the squared KKT residual at iterate `k + 1` is bounded almost surely
by the stochastic residual constant times the sum of the squared step and
projected-gradient error norms at `k` and `k - 1`. -/
theorem residual_sq_le_of_isAEAdmissiblePrefix
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    {N k : ℕ} (h_admissible : run.IsAEAdmissiblePrefix N)
    (hk_pos : 1 ≤ k) (hk : k < N) :
    ∀ᵐ ω ∂ℙ,
      KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 ≤
        stochasticResidualConstant h params.delta params.beta params.rho
            params.multiplierBound *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
            ‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  obtain ⟨run', hrun'_admissible, hpoint, hmultiplier, hstep, herror⟩ :=
    IsAEAdmissiblePrefix.exists_pathwiseVersion run N h_admissible
  filter_upwards [hpoint (k + 1), hmultiplier (k + 1), hstep k,
    hstep (k - 1), herror k, herror (k - 1)] with ω hpointSucc
      hmultiplierSucc hstepCurrent hstepPrevious herrorCurrent herrorPrevious
  have hbound := run'.residual_sq_le_of_isAdmissiblePrefix
    hrun'_admissible hk_pos hk ω
  simpa only [hpointSucc, hmultiplierSucc, hstepCurrent, hstepPrevious,
    herrorCurrent, herrorPrevious] using hbound

/-- Explicit segment, step, and multiplier bounds
control stationarity at the next point of a fixed stochastic path. -/
private lemma normPathStationaritySucc_le
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (ω : Ω)
    (hsegment :
      segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hstep : ‖run.step k ω‖ ≤ params.delta)
    (hmultiplier : ‖run.multiplier (k + 1) ω‖ ≤ params.multiplierBound) :
    ‖KKT.stationarity f c (run.point (k + 1) ω)
        (run.multiplier (k + 1) ω)‖ ≤
      LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ +
        ‖run.gradientError k ω‖ := by
  -- Rewrite stationarity through the pathwise perturbed normal equation.
  have hxCurrent : run.point k ω ∈ h.region :=
    hsegment (left_mem_segment ℝ _ _)
  have hxNext : run.point (k + 1) ω ∈ h.region :=
    hsegment (right_mem_segment ℝ _ _)
  have herror := norm_scaledConstraintGradientError_le run k ω hsegment hstep
  have hstationarityIdentity :
      KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω) =
        ((-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)) +
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)) - run.gradientError k ω := by
    rw [KKT.stationarity_def, run.gradientError_apply]
    simp only [sub_apply]
    have hnormal := perturbedMultiplierIdentity run k ω
    simp only [Base.positivePenaltyParameters_rho, Base.positivePenaltyParameters_beta] at hnormal
    linear_combination (norm := module) hnormal
  -- Lipschitz continuity converts both point differences to the current step.
  have hpointDistance :
      dist (run.point (k + 1) ω) (run.point k ω) = ‖run.step k ω‖ := by
    rw [run.point_succ, dist_eq_norm, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ ≤
        h.gradientLipschitz * ‖run.step k ω‖ := by
    calc
      ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ =
          dist (gradient f (run.point (k + 1) ω))
            (gradient f (run.point k ω)) := (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz *
          dist (run.point (k + 1) ω) (run.point k ω) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k + 1) ω) hxNext (run.point k ω) hxCurrent
      _ = h.gradientLipschitz * ‖run.step k ω‖ := by rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω)‖ ≤
        h.constraintGradientLipschitz * ‖run.step k ω‖ := by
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
      _ = h.constraintGradientLipschitz * ‖run.step k ω‖ := by
        rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
        h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step k ω‖ := by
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
      _ ≤ (h.constraintGradientLipschitz * ‖run.step k ω‖) *
          params.multiplierBound :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * params.multiplierBound *
          ‖run.step k ω‖ := by ring
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hproximalError :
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
            params.delta * ‖run.step k ω‖ := add_le_add_right herror _
      _ = LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ := by
        rw [LALM.primalConstant_def]
        ring
  -- Collect the deterministic terms before adding the estimator error once.
  have hdeterministic :
      ‖(-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
        LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ := by
    calc
      ‖(-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)‖ ≤
          ‖-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)‖ +
          ‖gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)‖ +
          ‖(EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)‖ := by
        have hfirst := norm_add_le
          (-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω))
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω))
        have hsecond := norm_add_le
          ((-(params.beta : ℝ) • run.step k ω +
              (params.rho : ℝ) • EqualityConstrained.constraintGradient c
                (run.point k ω) (constraintLinearizationError run k ω)) +
            (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)))
          ((EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω))
        linarith
      _ ≤ LALM.primalConstant h params.delta params.beta params.rho *
          ‖run.step k ω‖ + h.gradientLipschitz * ‖run.step k ω‖ +
          h.constraintGradientLipschitz * params.multiplierBound *
            ‖run.step k ω‖ :=
        add_le_add (add_le_add hproximalError hgradientDifference) hoperatorApplied
      _ = LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ := by
        rw [LALM.primalComparisonConstant_def]
        ring
  rw [hstationarityIdentity]
  calc
    ‖((-(params.beta : ℝ) • run.step k ω +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c
            (run.point k ω) (constraintLinearizationError run k ω)) +
        (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
          EqualityConstrained.constraintGradient c (run.point k ω))
            (run.multiplier (k + 1) ω)) - run.gradientError k ω‖ ≤
        ‖(-(params.beta : ℝ) • run.step k ω +
            (params.rho : ℝ) • EqualityConstrained.constraintGradient c
              (run.point k ω) (constraintLinearizationError run k ω)) +
          (gradient f (run.point (k + 1) ω) - gradient f (run.point k ω)) +
          (EqualityConstrained.constraintGradient c (run.point (k + 1) ω) -
            EqualityConstrained.constraintGradient c (run.point k ω))
              (run.multiplier (k + 1) ω)‖ + ‖run.gradientError k ω‖ :=
      norm_sub_le _ _
    _ ≤ LALM.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound * ‖run.step k ω‖ + ‖run.gradientError k ω‖ :=
      add_le_add hdeterministic (le_refl _)

/-- Fixed-path localization bounds imply the squared
KKT residual comparison used at one positive iteration. -/
theorem residual_sq_le_of_pathBounds
    (run : Trajectory (coeff := _root_.LALM.Parameters.positivePenaltyParameters)
      h oracle ℙ x₀ multiplier₀ params Q B b)
    (k : ℕ) (hk_pos : 1 ≤ k) (ω : Ω)
    (hsegmentCurrent :
      segment ℝ (run.point k ω) (run.point (k + 1) ω) ⊆ h.region)
    (hsegmentPrevious :
      segment ℝ (run.point (k - 1) ω) (run.point k ω) ⊆ h.region)
    (hstepCurrent : ‖run.step k ω‖ ≤ params.delta)
    (hstepPrevious : ‖run.step (k - 1) ω‖ ≤ params.delta)
    (hmultiplierCurrent : ‖run.multiplier k ω‖ ≤ params.multiplierBound)
    (hmultiplierNext : ‖run.multiplier (k + 1) ω‖ ≤ params.multiplierBound) :
    KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 ≤
      LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
  -- Square the fixed-path stationarity estimate and add harmless adjacent terms.
  have hstationarity := normPathStationaritySucc_le run k ω hsegmentCurrent
    hstepCurrent hmultiplierNext
  have hcomparisonNonneg :
      0 ≤ LALM.primalComparisonConstant h params.delta params.beta params.rho
        params.multiplierBound := by
    rw [LALM.primalComparisonConstant_def, LALM.primalConstant_def]
    positivity
  have hstationarityRightNonneg :
      0 ≤ LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound * ‖run.step k ω‖ +
        ‖run.gradientError k ω‖ := by
    positivity
  have hstationaritySquared :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        (LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound * ‖run.step k ω‖ +
          ‖run.gradientError k ω‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hstationarityRightNonneg).2 hstationarity
  have hstationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 * ‖run.step k ω‖ ^ 2 +
          2 * ‖run.gradientError k ω‖ ^ 2 := by
    calc
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.step k ω‖ +
            ‖run.gradientError k ω‖) ^ 2 := hstationaritySquared
      _ ≤ 2 *
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.step k ω‖) ^ 2 +
            2 * ‖run.gradientError k ω‖ ^ 2 := by
        nlinarith [sq_nonneg
          (LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound * ‖run.step k ω‖ -
            ‖run.gradientError k ω‖)]
      _ = 2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound ^ 2 * ‖run.step k ω‖ ^ 2 +
        2 * ‖run.gradientError k ω‖ ^ 2 := by ring
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hstationarityExpanded :
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
        2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound ^ 2 *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        2 * (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖KKT.stationarity f c (run.point (k + 1) ω)
          (run.multiplier (k + 1) ω)‖ ^ 2 ≤
          2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 * ‖run.step k ω‖ ^ 2 +
            2 * ‖run.gradientError k ω‖ ^ 2 := hstationaritySquare
      _ ≤ 2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          2 * (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
        have hstepCoefficientNonneg :
            0 ≤ 2 * LALM.primalComparisonConstant h params.delta params.beta
              params.rho params.multiplierBound ^ 2 :=
          mul_nonneg htwo (sq_nonneg _)
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) hstepCoefficientNonneg)
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg _)) htwo)
  -- Transport the fixed-path multiplier-increment estimate to feasibility.
  have hmultiplier := norm_multiplier_increment_sq_le_of_pathBounds run k hk_pos ω
    hsegmentCurrent hsegmentPrevious hstepCurrent hstepPrevious
    hmultiplierCurrent
  have hfeasibility :
      ‖c (run.point (k + 1) ω)‖ ^ 2 ≤
        LALM.multiplierPrimalConstant h params.delta params.beta params.rho
            params.multiplierBound / (params.rho : ℝ) ^ 2 *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
    calc
      ‖c (run.point (k + 1) ω)‖ ^ 2 =
          ‖run.multiplier (k + 1) ω - run.multiplier k ω‖ ^ 2 /
            (params.rho : ℝ) ^ 2 :=
        constraintNormSq_eq_multiplierIncrementNormSqDiv run k ω
      _ ≤ (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          LALM.multiplierErrorConstant h *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2)) /
            (params.rho : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmultiplier (sq_nonneg _)
      _ = LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2 *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
  -- The defining maximum dominates the step and error coefficients separately.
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
      0 ≤ ‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 := by positivity
  have herrorSumNonneg :
      0 ≤ ‖run.gradientError k ω‖ ^ 2 +
        ‖run.gradientError (k - 1) ω‖ ^ 2 := by positivity
  calc
    KKT.residual f c (run.point (k + 1) ω) (run.multiplier (k + 1) ω) ^ 2 =
        ‖KKT.stationarity f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω)‖ ^ 2 +
          ‖c (run.point (k + 1) ω)‖ ^ 2 := by
      rw [KKT.residual_def,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ (2 * LALM.primalComparisonConstant h params.delta params.beta params.rho
              params.multiplierBound ^ 2 +
            LALM.multiplierPrimalConstant h params.delta params.beta params.rho
              params.multiplierBound / (params.rho : ℝ) ^ 2) *
          (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
        (2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
          (‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by
      calc
        ‖KKT.stationarity f c (run.point (k + 1) ω)
            (run.multiplier (k + 1) ω)‖ ^ 2 +
            ‖c (run.point (k + 1) ω)‖ ^ 2 ≤
            (2 * LALM.primalComparisonConstant h params.delta params.beta
                params.rho params.multiplierBound ^ 2 *
              (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
            2 * (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2)) +
            (LALM.multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2 *
              (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
            LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2 *
              (‖run.gradientError k ω‖ ^ 2 +
                ‖run.gradientError (k - 1) ω‖ ^ 2)) :=
          add_le_add hstationarityExpanded hfeasibility
        _ = (2 * LALM.primalComparisonConstant h params.delta params.beta
                params.rho params.multiplierBound ^ 2 +
              LALM.multiplierPrimalConstant h params.delta params.beta params.rho
                params.multiplierBound / (params.rho : ℝ) ^ 2) *
            (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
          (2 + LALM.multiplierErrorConstant h / (params.rho : ℝ) ^ 2) *
            (‖run.gradientError k ω‖ ^ 2 +
              ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring
    _ ≤ LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2) +
      LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.gradientError k ω‖ ^ 2 +
          ‖run.gradientError (k - 1) ω‖ ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hprimalCoefficient hstepSumNonneg)
        (mul_le_mul_of_nonneg_right herrorCoefficient herrorSumNonneg)
    _ = LALM.stochasticResidualConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (‖run.step k ω‖ ^ 2 + ‖run.step (k - 1) ω‖ ^ 2 +
          ‖run.gradientError k ω‖ ^ 2 +
            ‖run.gradientError (k - 1) ω‖ ^ 2) := by ring

end LALM.StochasticRun.Trajectory

end
