/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Run
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Admissible prefix bounds for fixed-penalty LALM

Bounds on the initial multiplier and penalty-scaled constraint residual control
the effective multiplier in the primal normal equation. The scalar comparison
inequality then bounds the primal step at a regular point. When the step segment
stays in the regularity region, the perturbed multiplier estimate propagates
the multiplier bound. Induction bounds every completed step and every
multiplier through the endpoint of an admissible prefix.
-/

public section

open scoped InnerProductSpace NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

variable {ρ β Δ Λ : ℝ}

/-- Bounds on the initial residual and the multipliers through iteration `k`
bound the effective multiplier in the primal normal equation at `k`. -/
theorem norm_effectiveMultiplier_le
    (run : Run f c ρ β x₀ multiplier₀)
    (hInitialMultiplier : ‖multiplier₀‖ ≤ Λ) (hInitialResidual : ρ * ‖c x₀‖ ≤ Λ)
    (k : ℕ)
    (hMultiplier : ∀ j ≤ k, ‖run.multiplier j‖ ≤ Λ) :
    ‖run.multiplier k + ρ • c (run.point k)‖ ≤
      3 * Λ := by
  cases k with
  | zero =>
      -- At initialization the two defining parameter bounds control the two summands.
      rw [run.multiplier_zero, run.point_zero]
      calc
        ‖multiplier₀ + ρ • c x₀‖ ≤
            ‖multiplier₀‖ + ‖ρ • c x₀‖ := norm_add_le _ _
        _ = ‖multiplier₀‖ + ρ * ‖c x₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
        _ ≤ 3 * Λ := by
          have hboundNonneg : 0 ≤ Λ := (norm_nonneg multiplier₀).trans hInitialMultiplier
          linarith [hInitialMultiplier, hInitialResidual]
  | succ k =>
      -- The update rewrites the effective multiplier as `2 λ_{k+1} - λ_k`.
      have heffective :
          run.multiplier (k + 1) + ρ • c (run.point (k + 1)) =
            (2 : ℝ) • run.multiplier (k + 1) - run.multiplier k := by
        rw [run.multiplier_succ k]
        module
      rw [heffective]
      calc
        ‖(2 : ℝ) • run.multiplier (k + 1) - run.multiplier k‖ ≤
            ‖(2 : ℝ) • run.multiplier (k + 1)‖ + ‖run.multiplier k‖ :=
          norm_sub_le _ _
        _ = 2 * ‖run.multiplier (k + 1)‖ + ‖run.multiplier k‖ := by
          rw [norm_smul, Real.norm_ofNat]
        _ ≤ 3 * Λ := by
          have hnext := hMultiplier (k + 1) (Nat.le_refl _)
          have hprevious := hMultiplier k (Nat.le_succ k)
          linarith

/-- Regularity, an effective-multiplier bound, and the scalar comparison inequality
bound the norm of the primal step at a point in the regularity region. -/
theorem norm_step_le_of_norm_effectiveMultiplier_le
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀)
    (hComparison : h.gradientBound / β +
      3 * h.constraintGradientBound * Λ / (β + ρ * (h.licqModulus : ℝ) ^ 2) ≤ Δ)
    (k : ℕ) (hx : run.point k ∈ h.region)
    (heffective :
      ‖run.multiplier k + ρ • c (run.point k)‖ ≤
        3 * Λ) :
    ‖run.step k‖ ≤ Δ := by
  -- Apply the damped estimate to the exact model-optimality equation.
  have hestimate := (fderiv ℝ c (run.point k)).norm_le_of_dampedNormalEquation
    run.beta_pos run.rho_pos.le (NNReal.coe_pos.2 h.licqModulus_pos)
    (by simpa only [EqualityConstrained.constraintGradient_def] using
      h.licqLowerBound (run.point k) hx) (run.step k) (gradient f (run.point k))
    (run.multiplier k + ρ • c (run.point k))
    (by simpa only [EqualityConstrained.constraintGradient_def] using run.optimality k)
  have hgradient := h.norm_gradient_le (run.point k) hx
  -- Stay in the adjoint spelling used by the normal-equation estimate.
  have hoperator :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ ≤
        h.constraintGradientBound := by
    simpa only [EqualityConstrained.constraintGradient_def] using
      h.norm_constraintGradient_le (run.point k) hx
  have hdenom :
      0 < β + ρ * (h.licqModulus : ℝ) ^ 2 := by
    exact add_pos_of_pos_of_nonneg run.beta_pos
      (mul_nonneg run.rho_pos.le (sq_nonneg (h.licqModulus : ℝ)))
  have hgradientTerm :
      ‖gradient f (run.point k)‖ / β ≤ h.gradientBound / β :=
    (div_le_div_iff_of_pos_right run.beta_pos).2 hgradient
  have hproduct :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ *
          ‖run.multiplier k + ρ • c (run.point k)‖ ≤
        h.constraintGradientBound * (3 * Λ) :=
    mul_le_mul hoperator heffective (norm_nonneg _)
      (NNReal.coe_nonneg h.constraintGradientBound)
  have hconstraintTerm :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ *
          ‖run.multiplier k + ρ • c (run.point k)‖ /
            (β + ρ * (h.licqModulus : ℝ) ^ 2) ≤
        3 * h.constraintGradientBound * Λ /
            (β + ρ * (h.licqModulus : ℝ) ^ 2) := by
    rw [div_le_div_iff_of_pos_right hdenom]
    rw [show 3 * (h.constraintGradientBound : ℝ) * Λ =
      h.constraintGradientBound * (3 * Λ) by ring]
    exact hproduct
  calc
    ‖run.step k‖ ≤
        ‖gradient f (run.point k)‖ / β +
          ‖ContinuousLinearMap.adjoint (fderiv ℝ c (run.point k))‖ *
            ‖run.multiplier k + ρ • c (run.point k)‖ /
              (β + ρ * (h.licqModulus : ℝ) ^ 2) := by
      exact hestimate
    _ ≤ h.gradientBound / β +
        3 * h.constraintGradientBound * Λ /
          (β + ρ * (h.licqModulus : ℝ) ^ 2) :=
      add_le_add hgradientTerm hconstraintTerm
    _ ≤ Δ := hComparison

/-- A bounded step whose segment stays in the regularity region propagates the multiplier
bound under the scalar inequality from the perturbed multiplier estimate. -/
private lemma normMultiplier_succ_le_of_normStep_le
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀)
    (hDelta : 0 ≤ Δ)
    (hParameter : (h.gradientBound + β * Δ +
      ρ * h.constraintGradientBound * linearizationConstant h * Δ ^ 2) /
        h.licqModulus ≤ Λ)
    (k : ℕ)
    (hsegment : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hstep : ‖run.step k‖ ≤ Δ) :
    ‖run.multiplier (k + 1)‖ ≤ Λ := by
  -- LICQ converts the perturbed multiplier identity into a scalar norm estimate.
  have hx : run.point k ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hidentity :
      EqualityConstrained.constraintGradient c (run.point k)
          (run.multiplier (k + 1)) =
        -gradient f (run.point k) - β • run.step k +
          ρ • EqualityConstrained.constraintGradient c (run.point k)
            (run.error k) := by
    linear_combination (norm := module) run.perturbedMultiplierIdentity k
  have hstepSq : ‖run.step k‖ ^ 2 ≤ Δ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hDelta).2 hstep
  have herror := run.error_le h k hsegment
  have herrorBound :
      ‖run.error k‖ ≤ linearizationConstant h * Δ ^ 2 :=
    herror.trans (mul_le_mul_of_nonneg_left hstepSq (NNReal.coe_nonneg _))
  have hgradient := h.norm_gradient_le (run.point k) hx
  have hoperator := h.norm_constraintGradient_le (run.point k) hx
  have hperturbation :
      ‖ρ • EqualityConstrained.constraintGradient c (run.point k)
          (run.error k)‖ ≤
        ρ * h.constraintGradientBound * linearizationConstant h *
          Δ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos run.rho_pos]
    calc
      ρ *
          ‖EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ ≤
          ρ *
            (‖EqualityConstrained.constraintGradient c (run.point k)‖ *
              ‖run.error k‖) :=
        mul_le_mul_of_nonneg_left
          ((EqualityConstrained.constraintGradient c (run.point k)).le_opNorm
            (run.error k)) run.rho_pos.le
      _ ≤ ρ *
          (h.constraintGradientBound *
            (linearizationConstant h * Δ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hoperator herrorBound (norm_nonneg _)
            (NNReal.coe_nonneg h.constraintGradientBound)) run.rho_pos.le
      _ = ρ * h.constraintGradientBound * linearizationConstant h *
          Δ ^ 2 := by ring
  have hnormalBound :
      ‖EqualityConstrained.constraintGradient c (run.point k)
          (run.multiplier (k + 1))‖ ≤
        h.gradientBound + β * Δ +
          ρ * h.constraintGradientBound * linearizationConstant h *
            Δ ^ 2 := by
    rw [hidentity]
    calc
      ‖-gradient f (run.point k) - β • run.step k +
          ρ • EqualityConstrained.constraintGradient c (run.point k)
            (run.error k)‖ ≤
          ‖-gradient f (run.point k) - β • run.step k‖ +
            ‖ρ • EqualityConstrained.constraintGradient c (run.point k)
              (run.error k)‖ := norm_add_le _ _
      _ ≤ (‖gradient f (run.point k)‖ + β * ‖run.step k‖) +
          ‖ρ • EqualityConstrained.constraintGradient c (run.point k)
            (run.error k)‖ := by
        refine add_le_add ?_ le_rfl
        calc
          ‖-gradient f (run.point k) - β • run.step k‖ ≤
              ‖-gradient f (run.point k)‖ + ‖β • run.step k‖ :=
            norm_sub_le _ _
          _ = ‖gradient f (run.point k)‖ + β * ‖run.step k‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos run.beta_pos]
      _ ≤ h.gradientBound + β * Δ +
          ρ * h.constraintGradientBound * linearizationConstant h *
            Δ ^ 2 :=
        add_le_add (add_le_add hgradient (mul_le_mul_of_nonneg_left hstep run.beta_pos.le))
          hperturbation
  have hlicq := h.licqLowerBound (run.point k) hx (run.multiplier (k + 1))
  have hscaled :
      (h.licqModulus : ℝ) * ‖run.multiplier (k + 1)‖ ≤
        h.gradientBound + β * Δ +
          ρ * h.constraintGradientBound * linearizationConstant h *
            Δ ^ 2 := hlicq.trans hnormalBound
  have hquotient :
      ‖run.multiplier (k + 1)‖ ≤
        (h.gradientBound + β * Δ +
          ρ * h.constraintGradientBound * linearizationConstant h *
            Δ ^ 2) / h.licqModulus := by
    rw [le_div_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)]
    simpa only [mul_comm] using hscaled
  exact hquotient.trans hParameter

/-- In an admissible prefix of a fixed-penalty run, all completed step norms are at most
`Δ` and all multiplier norms through the endpoint are at most `Λ`, provided the
initial multiplier and scaled residual are bounded by `Λ` and the scalar step and
multiplier comparison inequalities hold. -/
theorem admissiblePrefix_bounds
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀)
    (hDelta : 0 ≤ Δ)
    (hInitialMultiplier : ‖multiplier₀‖ ≤ Λ) (hInitialResidual : ρ * ‖c x₀‖ ≤ Λ)
    (hComparison : h.gradientBound / β +
      3 * h.constraintGradientBound * Λ / (β + ρ * (h.licqModulus : ℝ) ^ 2) ≤ Δ)
    (hParameter : (h.gradientBound + β * Δ +
      ρ * h.constraintGradientBound * linearizationConstant h * Δ ^ 2) /
        h.licqModulus ≤ Λ)
    (N : ℕ) (h_admissible : run.IsAdmissiblePrefix h N) :
    (∀ k < N, ‖run.step k‖ ≤ Δ) ∧
      (∀ k ≤ N, ‖run.multiplier k‖ ≤ Λ) := by
  -- Induct on completed iterations while carrying both mutually supporting invariants.
  induction N with
  | zero =>
      constructor
      · intro k hk
        omega
      · intro k hk
        have hkzero : k = 0 := by omega
        subst k
        rw [run.multiplier_zero]
        exact hInitialMultiplier
  | succ N ih =>
      have hsegments := (run.isAdmissiblePrefix_iff h (N + 1)).1 h_admissible
      have hprefix : run.IsAdmissiblePrefix h N :=
        (run.isAdmissiblePrefix_iff h N).2 fun j hj ↦
          hsegments j (Nat.lt_succ_of_lt hj)
      have hbounds := ih hprefix
      have hsegment := hsegments N (Nat.lt_succ_self N)
      have hx : run.point N ∈ h.region := hsegment (left_mem_segment ℝ _ _)
      have heffective :=
        run.norm_effectiveMultiplier_le hInitialMultiplier hInitialResidual N hbounds.2
      have hnewStep :=
        run.norm_step_le_of_norm_effectiveMultiplier_le h hComparison N hx heffective
      have hnewMultiplier :=
        normMultiplier_succ_le_of_normStep_le h run hDelta hParameter N hsegment hnewStep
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

end LALM.Run
