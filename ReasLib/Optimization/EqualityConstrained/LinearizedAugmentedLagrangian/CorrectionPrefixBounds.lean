/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionRun
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step and multiplier bounds on corrected LALM prefixes

On an admissible deterministic prefix, every base step before the horizon
satisfies the step-radius bound, and every multiplier through the horizon
satisfies the prescribed multiplier bound. The induction uses the previous
multiplier bounds to control the effective multiplier and hence the next
base step. Admissibility and the base-step bound then give the new
multiplier bound.
-/

public section

open scoped InnerProductSpace NNReal

namespace LALM.Correction.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- Multiplier bounds through index `k` control the effective multiplier at `k`
by three times the parameter multiplier bound. -/
theorem norm_effectiveMultiplier_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ)
    (hMultiplier : ∀ j ≤ k, ‖run.multiplier j‖ ≤ params.multiplierBound) :
    ‖run.multiplier k + (params.rho : ℝ) • c (run.point k)‖ ≤
      3 * (params.multiplierBound : ℝ) := by
  cases k with
  | zero =>
      -- At initialization the two parameter bounds control the summands.
      rw [run.multiplier_zero, run.point_zero]
      calc
        ‖multiplier₀ + (params.rho : ℝ) • c x₀‖ ≤
            ‖multiplier₀‖ + ‖(params.rho : ℝ) • c x₀‖ := norm_add_le _ _
        _ = ‖multiplier₀‖ + params.rho * ‖c x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
        _ ≤ 3 * params.multiplierBound := by
          have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
          linarith [params.norm_multiplier₀_le, params.initialResidual_le]
  | succ k =>
      -- The classical corrected update rewrites the effective multiplier as `2λₖ₊₁-λₖ`.
      have heffective :
          run.multiplier (k + 1) + (params.rho : ℝ) • c (run.point (k + 1)) =
            (2 : ℝ) • run.multiplier (k + 1) - run.multiplier k := by
        rw [run.multiplier_succ_eq_add k]
        module
      rw [heffective]
      calc
        ‖(2 : ℝ) • run.multiplier (k + 1) - run.multiplier k‖ ≤
            ‖(2 : ℝ) • run.multiplier (k + 1)‖ + ‖run.multiplier k‖ :=
          norm_sub_le _ _
        _ = 2 * ‖run.multiplier (k + 1)‖ + ‖run.multiplier k‖ := by
          rw [norm_smul, Real.norm_ofNat]
        _ ≤ 3 * params.multiplierBound := by
          have hnext := hMultiplier (k + 1) (Nat.le_refl _)
          have hprevious := hMultiplier k (Nat.le_succ k)
          have hboundNonneg : (0 : ℝ) ≤ params.multiplierBound := by positivity
          linarith

/-- Region membership and multiplier bounds through index `k` bound the norm
of the corrected run's base step at `k` by `params.delta`. -/
theorem norm_baseStep_le_of_mem_region_of_multiplier_bounds
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hx : run.point k ∈ h.region)
    (hMultiplier : ∀ j ≤ k, ‖run.multiplier j‖ ≤ params.multiplierBound) :
    ‖run.baseStep k‖ ≤ params.delta := by
  -- Apply the damped estimate to the exact base-model optimality equation.
  have heffective := run.norm_effectiveMultiplier_le h params k hMultiplier
  have hestimate := ContinuousLinearMap.norm_le_of_dampedNormalEquation
    (fderiv ℝ c (run.point k)) run.beta_pos run.rho_pos.le (NNReal.coe_pos.2 h.licqModulus_pos)
    (by simpa only [EqualityConstrained.constraintGradient_def] using
      h.licqLowerBound (run.point k) hx)
    (run.baseStep k) (gradient f (run.point k))
    (run.multiplier k + (params.rho : ℝ) • c (run.point k))
    (by simpa only [EqualityConstrained.constraintGradient_def] using run.baseStepOptimality k)
  have hgradient := h.norm_gradient_le (run.point k) hx
  have hoperator :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ ≤
        h.constraintGradientBound := by
    simpa only [EqualityConstrained.constraintGradient_def] using
      h.norm_constraintGradient_le (run.point k) hx
  have hdenom :
      0 < (params.beta : ℝ) + params.rho * (h.licqModulus : ℝ) ^ 2 := by
    exact add_pos_of_pos_of_nonneg run.beta_pos
      (mul_nonneg run.rho_pos.le (sq_nonneg (h.licqModulus : ℝ)))
  have hgradientTerm :
      ‖gradient f (run.point k)‖ / params.beta ≤ h.gradientBound / params.beta :=
    (div_le_div_iff_of_pos_right run.beta_pos).2 hgradient
  have hproduct :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ *
          ‖run.multiplier k + params.rho • c (run.point k)‖ ≤
        h.constraintGradientBound * (3 * params.multiplierBound) :=
    mul_le_mul hoperator heffective (norm_nonneg _)
      (NNReal.coe_nonneg h.constraintGradientBound)
  have hconstraintTerm :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ *
          ‖run.multiplier k + params.rho • c (run.point k)‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) ≤
        3 * h.constraintGradientBound * params.multiplierBound /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := by
    rw [div_le_div_iff_of_pos_right hdenom]
    nlinarith
  calc
    ‖run.baseStep k‖ ≤
        ‖gradient f (run.point k)‖ / params.beta +
          ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ *
            ‖run.multiplier k + params.rho • c (run.point k)‖ /
              (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := hestimate
    _ ≤ h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) :=
      add_le_add hgradientTerm hconstraintTerm
    _ ≤ params.delta := params.comparisonBound_le

/-- An admissible corrected transition whose base step stays within `params.delta`
preserves the multiplier bound at the next index. -/
private lemma normMultiplier_succ_le_of_normBaseStep_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (k : ℕ) (hadm : IsAdmissible h (run.point k) (run.baseStep k))
    (hstep : ‖run.baseStep k‖ ≤ params.delta) :
    ‖run.multiplier (k + 1)‖ ≤ params.multiplierBound := by
  -- LICQ converts corrected perturbed stationarity into a multiplier estimate.
  have hx := base_mem_region h (run.point k) (run.baseStep k) hadm
  have hperturbed := perturbedMultiplierIdentity f c params.rho params.beta
    (run.point k) (run.multiplier k) (run.baseStep k) (run.minimizes_baseStep k)
  rw [← run.multiplier_succ k] at hperturbed
  have hidentity :
      EqualityConstrained.constraintGradient c (run.point k)
          (run.multiplier (k + 1)) =
        -gradient f (run.point k) - (params.beta : ℝ) • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k)) := by
    linear_combination (norm := module) hperturbed
  have herror := norm_error_le_factor h params.delta
    (run.point k) (run.baseStep k) hadm hstep
  have hstepSq : ‖run.baseStep k‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have herrorFactorNonneg : 0 ≤ errorFactor h params.delta := by
    rw [errorFactor_def, errorConstant_def]
    positivity
  have herrorBound :
      ‖error c (run.point k) (run.baseStep k)‖ ≤
        errorFactor h params.delta * (params.delta : ℝ) ^ 2 :=
    herror.trans (mul_le_mul_of_nonneg_left hstepSq herrorFactorNonneg)
  have hgradient := h.norm_gradient_le (run.point k) hx
  have hoperator := h.norm_constraintGradient_le (run.point k) hx
  have hperturbation :
      ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
          (error c (run.point k) (run.baseStep k))‖ ≤
        params.rho * h.constraintGradientBound * errorFactor h params.delta *
          (params.delta : ℝ) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
    calc
      params.rho * ‖EqualityConstrained.constraintGradient c (run.point k)
          (error c (run.point k) (run.baseStep k))‖ ≤
          params.rho * (‖EqualityConstrained.constraintGradient c (run.point k)‖ *
            ‖error c (run.point k) (run.baseStep k)‖) :=
        mul_le_mul_of_nonneg_left
          ((EqualityConstrained.constraintGradient c (run.point k)).le_opNorm
            (error c (run.point k) (run.baseStep k))) run.rho_pos.le
      _ ≤ params.rho *
          (h.constraintGradientBound *
            (errorFactor h params.delta * (params.delta : ℝ) ^ 2)) := by
        gcongr
      _ = params.rho * h.constraintGradientBound * errorFactor h params.delta *
          (params.delta : ℝ) ^ 2 := by ring
  have hnormalBound :
      ‖EqualityConstrained.constraintGradient c (run.point k)
          (run.multiplier (k + 1))‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2 := by
    rw [hidentity]
    calc
      ‖-gradient f (run.point k) - params.beta • run.baseStep k +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))‖ ≤
          ‖-gradient f (run.point k) - params.beta • run.baseStep k‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
              (error c (run.point k) (run.baseStep k))‖ := norm_add_le _ _
      _ ≤ (‖gradient f (run.point k)‖ + params.beta * ‖run.baseStep k‖) +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c (run.point k)
            (error c (run.point k) (run.baseStep k))‖ := by
        gcongr
        calc
          ‖-gradient f (run.point k) - (params.beta : ℝ) • run.baseStep k‖ ≤
              ‖-gradient f (run.point k)‖ + ‖(params.beta : ℝ) • run.baseStep k‖ :=
            norm_sub_le _ _
          _ = ‖gradient f (run.point k)‖ + params.beta * ‖run.baseStep k‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos run.beta_pos]
      _ ≤ h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hstep run.beta_pos.le]
  have hlicq := h.licqLowerBound (run.point k) hx (run.multiplier (k + 1))
  have hscaled :
      (h.licqModulus : ℝ) * ‖run.multiplier (k + 1)‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2 := hlicq.trans hnormalBound
  have hquotient :
      ‖run.multiplier (k + 1)‖ ≤
        (h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2) / h.licqModulus := by
    rw [le_div_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)]
    simpa only [mul_comm] using hscaled
  exact hquotient.trans params.parameterBound_le

/-- An admissible corrected prefix bounds every base step below the horizon by
`params.delta` and every multiplier through the horizon by `params.multiplierBound`. -/
theorem admissiblePrefix_normBounds
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (N : ℕ) (h_admissible : run.IsAdmissiblePrefix h N) :
    (∀ k < N, ‖run.baseStep k‖ ≤ params.delta) ∧
      (∀ k ≤ N, ‖run.multiplier k‖ ≤ params.multiplierBound) := by
  -- Induct on completed corrected transitions while carrying both invariants.
  induction N with
  | zero =>
      constructor
      · intro k hk
        omega
      · intro k hk
        have hkzero : k = 0 := by omega
        subst k
        rw [run.multiplier_zero]
        exact params.norm_multiplier₀_le
  | succ N ih =>
      have hadmissible := (run.isAdmissiblePrefix_iff h (N + 1)).1 h_admissible
      have hprefix : run.IsAdmissiblePrefix h N :=
        (run.isAdmissiblePrefix_iff h N).2 fun j hj ↦
          hadmissible j (Nat.lt_succ_of_lt hj)
      have hbounds := ih hprefix
      have htransition := hadmissible N (Nat.lt_succ_self N)
      have hx := base_mem_region h (run.point N) (run.baseStep N) htransition
      have hnewStep :=
        norm_baseStep_le_of_mem_region_of_multiplier_bounds h params run N hx hbounds.2
      have hnewMultiplier :=
        normMultiplier_succ_le_of_normBaseStep_le h params run N htransition hnewStep
      constructor
      · intro k hk
        by_cases hkold : k < N
        · exact hbounds.1 k hkold
        · have hkeq : k = N := by omega
          simpa only [hkeq] using hnewStep
      · intro k hk
        by_cases hkold : k ≤ N
        · exact hbounds.2 k hkold
        · have hkeq : k = N + 1 := by omega
          simpa only [hkeq] using hnewMultiplier

/-- Every base step below the horizon of an admissible corrected prefix has norm
at most `params.delta`. -/
theorem norm_baseStep_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix h N) (hk : k < N) :
    ‖run.baseStep k‖ ≤ params.delta := by
  -- Project the primal half of the simultaneous prefix invariant.
  exact (run.admissiblePrefix_normBounds h params N h_admissible).1 k hk

/-- Every multiplier through the horizon of an admissible corrected prefix has norm
at most `params.multiplierBound`. -/
theorem norm_multiplier_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    {N k : ℕ} (h_admissible : run.IsAdmissiblePrefix h N) (hk : k ≤ N) :
    ‖run.multiplier k‖ ≤ params.multiplierBound := by
  -- Project the dual half of the simultaneous prefix invariant.
  exact (run.admissiblePrefix_normBounds h params N h_admissible).2 k hk

end LALM.Correction.Run

end
