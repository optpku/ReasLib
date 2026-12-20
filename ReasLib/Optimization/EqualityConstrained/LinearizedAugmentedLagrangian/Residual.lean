/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.KKT
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.MultiplierBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKT residual bounds for fixed-penalty LALM

Stationarity at the next iterate is bounded by the current step using the
perturbed model identity. The squared feasibility residual equals the squared
multiplier increment divided by the squared penalty. With adjacent regular
segments and the step and multiplier bounds, the aggregate squared KKT residual
is controlled by the sum of the two squared steps. The module also defines the
deterministic complexity coefficient obtained by multiplying this residual
comparison constant by the Lyapunov budget.
-/

public section

open scoped NNReal

namespace LALM

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

namespace Residual

/-- The scalar aggregation turning primal and multiplier–primal comparison
constants into a squared KKT-residual comparison constant. -/
@[expose] noncomputable def comparisonConstant
    (primalComparison multiplierPrimal penalty : ℝ) : ℝ :=
  primalComparison ^ 2 + multiplierPrimal / penalty ^ 2

/-- The squared KKT-residual comparison constant is the squared primal
comparison constant plus the multiplier–primal constant divided by the squared penalty. -/
theorem comparisonConstant_def
    (primalComparison multiplierPrimal penalty : ℝ) :
    comparisonConstant primalComparison multiplierPrimal penalty =
      primalComparison ^ 2 + multiplierPrimal / penalty ^ 2 := rfl

/-- The deterministic residual-complexity coefficient scales the Lyapunov
budget, consisting of the squared step radius plus eight times the Lyapunov
gap divided by the proximal parameter, by the squared-residual coefficient. -/
@[expose] noncomputable def deterministicComplexityConstant
    (coefficient radius gap beta : ℝ) : ℝ :=
  coefficient * (radius ^ 2 + 8 * gap / beta)

end Residual

/-- The residual comparison constant for a regularity certificate combines the
squared primal comparison constant with the penalty-scaled multiplier–primal
comparison constant determined by the LICQ modulus. -/
@[expose] noncomputable def residualComparisonConstant (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) : ℝ :=
  let primalStep : ℝ :=
    beta + rho * h.constraintGradientBound * linearizationConstant h * delta
  let primalComparison : ℝ :=
    primalStep + h.gradientLipschitz + h.constraintGradientLipschitz * multiplierBound
  let multiplierPrimal : ℝ :=
    (4 / (h.licqModulus : ℝ) ^ 2) * max (primalStep ^ 2) (primalComparison ^ 2)
  Residual.comparisonConstant primalComparison multiplierPrimal rho

/-- The deterministic squared KKT-residual coefficient is the squared primal
comparison coefficient plus the multiplier–primal coefficient divided by the squared penalty. -/
theorem residualComparisonConstant_def (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    residualComparisonConstant h delta beta rho multiplierBound =
      Uncorrected.primalComparisonConstant h delta beta rho multiplierBound ^ 2 +
        Uncorrected.multiplierPrimalConstant h delta beta rho multiplierBound / rho ^ 2 := rfl

/-- The deterministic squared KKT-residual coefficient is nonnegative for all
real radius, proximal, penalty, and multiplier-bound parameters. -/
theorem residualComparisonConstant_nonneg (h : EqualityConstrained.Regularity f c)
    (delta beta rho multiplierBound : ℝ) :
    0 ≤ residualComparisonConstant h delta beta rho multiplierBound := by
  rw [residualComparisonConstant_def]
  unfold Uncorrected.multiplierPrimalConstant
  positivity

namespace Run

variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {ρ β : ℝ}

/-- When the current segment lies in the regularity region, a step of norm at
most `Δ` and a next multiplier of norm at most `Λ` bound next-iterate
stationarity by the primal comparison coefficient times the current step norm. -/
private lemma norm_stationarity_succ_le_of_step_bound
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀) (Δ Λ : ℝ) {k : ℕ}
    (hsegment : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hstep : ‖run.step k‖ ≤ Δ)
    (hmultiplier : ‖run.multiplier (k + 1)‖ ≤ Λ) :
    ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ≤
      Uncorrected.primalComparisonConstant h Δ β ρ Λ * ‖run.step k‖ := by
  have hxCurrent : run.point k ∈ h.region :=
    hsegment (left_mem_segment ℝ _ _)
  have hxNext : run.point (k + 1) ∈ h.region :=
    hsegment (right_mem_segment ℝ _ _)
  have herror := run.norm_scaled_constraintGradient_error_le h k hsegment hstep
  -- Rearrange the perturbed multiplier identity into the three stationarity terms.
  have hstationarityIdentity :
      KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1)) =
        (-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)) +
        (gradient f (run.point (k + 1)) - gradient f (run.point k)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1)) := by
    rw [KKT.stationarity_def]
    simp only [sub_apply]
    linear_combination (norm := module) run.perturbedMultiplierIdentity k
  -- The point update identifies all regularity distances with the current step norm.
  have hpointDistance :
      dist (run.point (k + 1)) (run.point k) = ‖run.step k‖ := by
    rw [run.point_succ, dist_eq_norm, add_sub_cancel_left]
  have hgradientDifference :
      ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖ ≤
        h.gradientLipschitz * ‖run.step k‖ := by
    calc
      ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖ =
          dist (gradient f (run.point (k + 1))) (gradient f (run.point k)) :=
        (dist_eq_norm _ _).symm
      _ ≤ h.gradientLipschitz * dist (run.point (k + 1)) (run.point k) :=
        h.lipschitzOn_gradient.dist_le_mul
          (run.point (k + 1)) hxNext (run.point k) hxCurrent
      _ = h.gradientLipschitz * ‖run.step k‖ := by rw [hpointDistance]
  have hoperatorDifference :
      ‖EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k)‖ ≤
        h.constraintGradientLipschitz * ‖run.step k‖ := by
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
      _ = h.constraintGradientLipschitz * ‖run.step k‖ := by
        rw [hpointDistance]
  have hoperatorApplied :
      ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ ≤
        h.constraintGradientLipschitz * Λ * ‖run.step k‖ := by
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
      _ ≤ (h.constraintGradientLipschitz * ‖run.step k‖) *
          Λ :=
        mul_le_mul hoperatorDifference hmultiplier (norm_nonneg _)
          (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
      _ = h.constraintGradientLipschitz * Λ *
          ‖run.step k‖ := by ring
  -- Combine the proximal and linearization-error terms into the primal constant.
  have hproximalError :
      ‖-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ ≤
        Uncorrected.primalConstant h Δ β ρ * ‖run.step k‖ := by
    calc
      ‖-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ ≤
          ‖-β • run.step k‖ +
            ‖ρ •
              EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ :=
        norm_add_le _ _
      _ = β * ‖run.step k‖ +
          ‖ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos run.beta_pos]
      _ ≤ β * ‖run.step k‖ +
          ρ * h.constraintGradientBound * linearizationConstant h * Δ *
            ‖run.step k‖ := add_le_add_right herror _
      _ = Uncorrected.primalConstant h Δ β ρ * ‖run.step k‖ := by
        unfold Uncorrected.primalConstant
        ring
  -- Apply the three termwise estimates and collect their named coefficients.
  rw [hstationarityIdentity]
  calc
    ‖(-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)) +
        (gradient f (run.point (k + 1)) - gradient f (run.point k)) +
        (EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ ≤
        ‖-β • run.step k +
          ρ •
            EqualityConstrained.constraintGradient c (run.point k) (run.error k)‖ +
        ‖gradient f (run.point (k + 1)) - gradient f (run.point k)‖ +
        ‖(EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1))‖ := by
      have hfirst := norm_add_le
        (-β • run.step k +
          ρ • EqualityConstrained.constraintGradient c
            (run.point k) (run.error k))
        (gradient f (run.point (k + 1)) - gradient f (run.point k))
      have hsecond := norm_add_le
        ((-β • run.step k +
            ρ • EqualityConstrained.constraintGradient c
              (run.point k) (run.error k)) +
          (gradient f (run.point (k + 1)) - gradient f (run.point k)))
        ((EqualityConstrained.constraintGradient c (run.point (k + 1)) -
          EqualityConstrained.constraintGradient c (run.point k))
            (run.multiplier (k + 1)))
      linarith
    _ ≤ Uncorrected.primalConstant h Δ β ρ * ‖run.step k‖ +
        h.gradientLipschitz * ‖run.step k‖ +
        h.constraintGradientLipschitz * Λ * ‖run.step k‖ :=
      add_le_add (add_le_add hproximalError hgradientDifference) hoperatorApplied
    _ = Uncorrected.primalComparisonConstant h Δ β ρ Λ * ‖run.step k‖ := by
      unfold Uncorrected.primalComparisonConstant
      ring

/-- The squared feasibility residual at the next iterate equals the squared
multiplier increment divided by the squared penalty. -/
private lemma constraint_norm_sq_eq_multiplier_increment_norm_sq_div
    (run : Run f c ρ β x₀ multiplier₀) (k : ℕ) :
    ‖c (run.point (k + 1))‖ ^ 2 =
      ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / ρ ^ 2 := by
  -- Normalize the update law and cancel the positive penalty factor.
  rw [run.multiplier_succ k, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos run.rho_pos]
  field_simp [ne_of_gt run.rho_pos]

/-- On a fixed-penalty run, the squared aggregate KKT residual at iteration
`k + 1` is bounded by the residual comparison coefficient times the sum of
the squared steps at `k` and `k - 1`. The two segments must lie in the regularity
region, both step norms must be at most `Δ`, and both multiplier norms at
`k` and `k + 1` must be at most `Λ`. -/
theorem residual_sq_le_of_step_bounds
    (h : EqualityConstrained.Regularity f c)
    (run : Run f c ρ β x₀ multiplier₀) (Δ Λ : ℝ)
    {k : ℕ} (hk_pos : 1 ≤ k)
    (hsegmentCurrent : segment ℝ (run.point k) (run.point (k + 1)) ⊆ h.region)
    (hsegmentPrevious : segment ℝ (run.point (k - 1)) (run.point (k - 1 + 1)) ⊆ h.region)
    (hstepCurrent : ‖run.step k‖ ≤ Δ) (hstepPrevious : ‖run.step (k - 1)‖ ≤ Δ)
    (hmultiplierCurrent : ‖run.multiplier k‖ ≤ Λ)
    (hmultiplierNext : ‖run.multiplier (k + 1)‖ ≤ Λ) :
    KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
      residualComparisonConstant h Δ β ρ Λ *
        (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
  -- Bound stationarity by the current step and square the nonnegative inequality.
  have hstationarity :=
    norm_stationarity_succ_le_of_step_bound h run Δ Λ hsegmentCurrent hstepCurrent
      hmultiplierNext
  have hcomparisonNonneg :
      0 ≤ Uncorrected.primalComparisonConstant h Δ β ρ Λ := by
    have hΔ : 0 ≤ Δ := (norm_nonneg _).trans hstepCurrent
    have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hmultiplierNext
    unfold Uncorrected.primalComparisonConstant Uncorrected.primalConstant
    exact add_nonneg
      (add_nonneg
        (add_nonneg run.beta_pos.le
          (mul_nonneg
            (mul_nonneg (mul_nonneg run.rho_pos.le h.constraintGradientBound.coe_nonneg)
              (linearizationConstant h).coe_nonneg) hΔ))
        h.gradientLipschitz.coe_nonneg)
      (mul_nonneg h.constraintGradientLipschitz.coe_nonneg hΛ)
  have hstationaritySquare :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 ≤
        Uncorrected.primalComparisonConstant h Δ β ρ Λ ^ 2 * ‖run.step k‖ ^ 2 := by
    have hsquared :=
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hcomparisonNonneg (norm_nonneg _))).2 hstationarity
    simpa only [mul_pow] using hsquared
  have hstationarityExpanded :
      ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 ≤
        Uncorrected.primalComparisonConstant h Δ β ρ Λ ^ 2 *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) :=
    hstationaritySquare.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  -- Convert feasibility to the multiplier increment and apply the two-step estimate.
  have hmultiplier :=
    run.norm_multiplier_succ_sub_sq_le_of_step_bounds h Δ Λ hk_pos hsegmentCurrent
      hsegmentPrevious hstepCurrent hstepPrevious hmultiplierCurrent
  have hfeasibility :
      ‖c (run.point (k + 1))‖ ^ 2 ≤
        Uncorrected.multiplierPrimalConstant h Δ β ρ Λ / ρ ^ 2 *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    calc
      ‖c (run.point (k + 1))‖ ^ 2 =
          ‖run.multiplier (k + 1) - run.multiplier k‖ ^ 2 / ρ ^ 2 :=
        constraint_norm_sq_eq_multiplier_increment_norm_sq_div run k
      _ ≤ (Uncorrected.multiplierPrimalConstant h Δ β ρ Λ *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2)) / ρ ^ 2 :=
        div_le_div_of_nonneg_right hmultiplier (sq_nonneg _)
      _ = Uncorrected.multiplierPrimalConstant h Δ β ρ Λ / ρ ^ 2 *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by ring
  -- Expose the two residual components, add their estimates, and factor the sum.
  calc
    KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 =
        ‖KKT.stationarity f c (run.point (k + 1)) (run.multiplier (k + 1))‖ ^ 2 +
          ‖c (run.point (k + 1))‖ ^ 2 := by
      rw [KKT.residual_def,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    _ ≤ Uncorrected.primalComparisonConstant h Δ β ρ Λ ^ 2 *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) +
        Uncorrected.multiplierPrimalConstant h Δ β ρ Λ / ρ ^ 2 *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) :=
      add_le_add hstationarityExpanded hfeasibility
    _ = residualComparisonConstant h Δ β ρ Λ *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
      rw [residualComparisonConstant_def]
      ring

end Run

end LALM

end
