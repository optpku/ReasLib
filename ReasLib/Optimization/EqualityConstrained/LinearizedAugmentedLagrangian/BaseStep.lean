/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunConstruction
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for a base linearized augmented Lagrangian step

The primal step minimizes the linearized model, and the multiplier update
adds the penalty times the constraint at the new point. Expressing the
model stationarity equation using this updated multiplier introduces the
constraint Taylor remainder. On a segment contained in the regularity
region, the remainder is bounded quadratically in the step norm. The
parameter inequalities then give bounds on the primal step radius and
the updated multiplier under the respective gradient and regularity
hypotheses.

## References

* Benqi Liu, Kangkang Deng, Zichen Wang, and Zaiwen Wen,
  *A Fixed-Penalty Linearized Augmented Lagrangian Method with Classical
  Multiplier Updates*, Section 3.
-/

public section

open scoped InnerProductSpace LALM NNReal

namespace LALM.FiniteStopped

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- At a regular point, bounds on the model gradient and effective multiplier imply
that a minimizer of the explicit-gradient model lies within the step radius. -/
theorem normBaseStep_le_of_minimizes
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ h.region)
    (hgradient : ‖g‖ ≤ h.gradientBound)
    (heffective :
      ‖multiplier + (params.rho : ℝ) • c x‖ ≤
        3 * params.multiplierBound)
    (hp : IsMinOn
      (LALM.stepModelWithGradient c g params.rho params.beta x multiplier)
        Set.univ p) :
    ‖p‖ ≤ params.delta := by
  have hoptimality := LALM.stepModelWithGradientOptimality c g params.rho params.beta
    x multiplier p hp
  have hequation :
      (params.beta : ℝ) • p +
          (params.rho : ℝ) • (fderiv ℝ c x).adjoint (fderiv ℝ c x p) =
        -g - (fderiv ℝ c x).adjoint
          (multiplier + (params.rho : ℝ) • c x) := by
    simp only [EqualityConstrained.constraintGradient_def, map_add, map_smul]
      at hoptimality ⊢
    linear_combination (norm := module) hoptimality
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 ≤ (params.rho : ℝ) := params.spec.1.2.2.1.le
  have hestimate := ContinuousLinearMap.norm_le_of_dampedNormalEquation
    (fderiv ℝ c x) hbeta hrho (NNReal.coe_pos.2 h.licqModulus_pos)
    (by simpa only [EqualityConstrained.constraintGradient_def] using
      h.licqLowerBound x hx) p g
    (multiplier + params.rho • c x) hequation
  have hoperator :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c x)‖ ≤
        h.constraintGradientBound := by
    simpa only [EqualityConstrained.constraintGradient_def] using
      h.norm_constraintGradient_le x hx
  have hdenom :
      0 < (params.beta : ℝ) + params.rho * (h.licqModulus : ℝ) ^ 2 :=
    add_pos_of_pos_of_nonneg hbeta
      (mul_nonneg hrho (sq_nonneg (h.licqModulus : ℝ)))
  have hgradientTerm :
      ‖g‖ / params.beta ≤ h.gradientBound / params.beta :=
    (div_le_div_iff_of_pos_right hbeta).2 hgradient
  have hproduct :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c x)‖ *
          ‖multiplier + params.rho • c x‖ ≤
        h.constraintGradientBound * (3 * params.multiplierBound) :=
    mul_le_mul hoperator heffective (norm_nonneg _)
      (NNReal.coe_nonneg h.constraintGradientBound)
  have hconstraintTerm :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c x)‖ *
          ‖multiplier + params.rho • c x‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) ≤
        3 * h.constraintGradientBound * params.multiplierBound /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := by
    rw [div_le_div_iff_of_pos_right hdenom]
    nlinarith
  calc
    ‖p‖ ≤ ‖g‖ / params.beta +
        ‖ContinuousLinearMap.adjoint (fderiv ℝ c x)‖ *
          ‖multiplier + params.rho • c x‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := hestimate
    _ ≤ h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) :=
      add_le_add hgradientTerm hconstraintTerm
    _ ≤ params.delta := params.comparisonBound_le

/-- The base multiplier update adds the penalty times the constraint value at the
uncorrected endpoint `x + p`. -/
@[expose] noncomputable def baseNextMultiplier
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  multiplier + rho • c (x + p)

/-- The constraint Taylor remainder at the uncorrected endpoint `x + p` after
subtracting the constraint value and its first derivative along `p` at `x`. -/
@[expose] noncomputable def baseLinearizationError
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  c (x + p) - c x - fderiv ℝ c x p

/-- The base multiplier update is the incoming multiplier plus the penalty times
the endpoint constraint value. -/
theorem baseNextMultiplier_def
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    baseNextMultiplier c rho x multiplier p = multiplier + rho • c (x + p) := rfl

/-- The base linearization error is the endpoint constraint minus its first-order
Taylor approximation at the current point. -/
theorem baseLinearizationError_def
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x p : EuclideanSpace ℝ (Fin n)) :
    baseLinearizationError c x p = c (x + p) - c x - fderiv ℝ c x p := rfl

/-- A minimizing base step satisfies the perturbed normal equation with the
updated multiplier and a penalty-scaled constraint Taylor remainder. -/
theorem basePerturbedMultiplierIdentity_of_minimizes
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (rho beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (LALM.stepModelWithGradient c g rho beta x multiplier)
      Set.univ p) :
    g + EqualityConstrained.constraintGradient c x
        (baseNextMultiplier c rho x multiplier p) + beta • p =
      rho • EqualityConstrained.constraintGradient c x
        (baseLinearizationError c x p) := by
  rw [baseNextMultiplier_def, baseLinearizationError_def]
  simp only [map_add, map_sub, map_smul]
  have hstationary := LALM.stepModelWithGradientOptimality c g rho beta x multiplier p hp
  simp only [map_add, map_smul] at hstationary
  linear_combination (norm := module) hstationary

/-- For positive penalty and proximal coefficients, the canonical model step
satisfies the perturbed normal equation at the updated multiplier. -/
theorem canonicalModelStep_perturbedMultiplierIdentity
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    g + EqualityConstrained.constraintGradient c x
        (baseNextMultiplier c rho x multiplier
          (LALM.Run.modelStep c rho beta x g multiplier)) +
        beta • LALM.Run.modelStep c rho beta x g multiplier =
      rho • EqualityConstrained.constraintGradient c x
        (baseLinearizationError c x
          (LALM.Run.modelStep c rho beta x g multiplier)) := by
  exact basePerturbedMultiplierIdentity_of_minimizes c g rho beta x multiplier
    (LALM.Run.modelStep c rho beta x g multiplier)
    (LALM.Run.modelStep_minimizes c rho beta x g multiplier hrho hbeta)

/-- A segment in the regularity region gives a quadratic norm bound on the
constraint Taylor remainder, with half the constraint-gradient Lipschitz constant. -/
theorem baseLinearizationError_norm_le_of_segment
    (h : EqualityConstrained.Regularity f c)
    (x p : EuclideanSpace ℝ (Fin n))
    (hsegment : segment ℝ x (x + p) ⊆ h.region) :
    ‖baseLinearizationError c x p‖ ≤
      LALM.linearizationConstant h * ‖p‖ ^ 2 := by
  have hremainder := norm_sub_sub_fderiv_le c h.constraintGradientLipschitz
    h.region x (x + p)
    (fun _ hz ↦ h.differentiableAt_constraint hz)
    h.lipschitzOn_constraintFDeriv hsegment
  simpa only [baseLinearizationError, add_sub_cancel_left,
    LALM.linearizationConstant_def, NNReal.coe_div, NNReal.coe_ofNat] using
    hremainder

/-- On a regular segment, a step within the radius controls the constraint
gradient applied to the penalty-scaled Taylor remainder. -/
theorem normScaledBaseConstraintGradientError_le
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x p : EuclideanSpace ℝ (Fin n))
    (hsegment : segment ℝ x (x + p) ⊆ h.region)
    (hstep : ‖p‖ ≤ params.delta) :
    ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
        (baseLinearizationError c x p)‖ ≤
      params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
        params.delta * ‖p‖ := by
  have hx : x ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hoperator := h.norm_constraintGradient_le x hx
  have herror := baseLinearizationError_norm_le_of_segment h x p hsegment
  have happlication :
      ‖EqualityConstrained.constraintGradient c x
          (baseLinearizationError c x p)‖ ≤
        h.constraintGradientBound * ‖baseLinearizationError c x p‖ :=
    (EqualityConstrained.constraintGradient c x).le_opNorm
      (baseLinearizationError c x p) |>.trans
        (mul_le_mul_of_nonneg_right hoperator (norm_nonneg _))
  have hlinearized :
      ‖EqualityConstrained.constraintGradient c x
          (baseLinearizationError c x p)‖ ≤
        h.constraintGradientBound *
          (LALM.linearizationConstant h * ‖p‖ ^ 2) :=
    happlication.trans
      (mul_le_mul_of_nonneg_left herror
        (NNReal.coe_nonneg h.constraintGradientBound))
  have hstepProduct : ‖p‖ * ‖p‖ ≤ params.delta * ‖p‖ :=
    mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  have hcoefficientNonneg :
      0 ≤ (params.rho : ℝ) * h.constraintGradientBound *
        LALM.linearizationConstant h := by positivity
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrho]
  calc
    params.rho * ‖EqualityConstrained.constraintGradient c x
        (baseLinearizationError c x p)‖ ≤
        params.rho * (h.constraintGradientBound *
          (LALM.linearizationConstant h * ‖p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hlinearized hrho.le
    _ = (params.rho * h.constraintGradientBound *
        LALM.linearizationConstant h) * (‖p‖ * ‖p‖) := by ring
    _ ≤ (params.rho * h.constraintGradientBound *
        LALM.linearizationConstant h) * (params.delta * ‖p‖) :=
      mul_le_mul_of_nonneg_left hstepProduct hcoefficientNonneg
    _ = params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
        params.delta * ‖p‖ := by ring

/-- A minimizing base step on a regular segment preserves the multiplier bound
when its norm and the model gradient satisfy their prescribed bounds. -/
theorem normBaseNextMultiplier_le_of_minimizes
    (h : EqualityConstrained.Regularity f c)
    (params : LALM.Parameters h x₀ multiplier₀)
    (x g p : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hsegment : segment ℝ x (x + p) ⊆ h.region)
    (hstep : ‖p‖ ≤ params.delta)
    (hgradient : ‖g‖ ≤ h.gradientBound)
    (hp : IsMinOn
      (LALM.stepModelWithGradient c g params.rho params.beta x multiplier)
        Set.univ p) :
    ‖baseNextMultiplier c params.rho x multiplier p‖ ≤
      params.multiplierBound := by
  have hperturbed := basePerturbedMultiplierIdentity_of_minimizes c g
    params.rho params.beta x multiplier p hp
  have hidentity :
      EqualityConstrained.constraintGradient c x
          (baseNextMultiplier c params.rho x multiplier p) =
        -g - (params.beta : ℝ) • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p) := by
    linear_combination (norm := module) hperturbed
  have hperturbation := normScaledBaseConstraintGradientError_le h params x p
    hsegment hstep
  have hperturbationBound :
      ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
          (baseLinearizationError c x p)‖ ≤
        params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
          (params.delta : ℝ) ^ 2 := by
    calc
      ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
          (baseLinearizationError c x p)‖ ≤
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            params.delta * ‖p‖ := hperturbation
      _ ≤ params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
          params.delta * params.delta :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
          (params.delta : ℝ) ^ 2 := by ring
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hnormalBound :
      ‖EqualityConstrained.constraintGradient c x
          (baseNextMultiplier c params.rho x multiplier p)‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            (params.delta : ℝ) ^ 2 := by
    rw [hidentity]
    calc
      ‖-g - params.beta • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)‖ ≤
          ‖-g - params.beta • p‖ +
            ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
              (baseLinearizationError c x p)‖ := norm_add_le _ _
      _ ≤ (‖g‖ + params.beta * ‖p‖) +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (baseLinearizationError c x p)‖ := by
        gcongr
        calc
          ‖-g - (params.beta : ℝ) • p‖ ≤
              ‖-g‖ + ‖(params.beta : ℝ) • p‖ := norm_sub_le _ _
          _ = ‖g‖ + params.beta * ‖p‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hbeta]
      _ ≤ h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            (params.delta : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hstep hbeta.le,
          hperturbationBound]
  have hx : x ∈ h.region := hsegment (left_mem_segment ℝ _ _)
  have hlicq := h.licqLowerBound x hx
    (baseNextMultiplier c params.rho x multiplier p)
  have hscaled :
      (h.licqModulus : ℝ) *
          ‖baseNextMultiplier c params.rho x multiplier p‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            (params.delta : ℝ) ^ 2 :=
    hlicq.trans hnormalBound
  have hquotient :
      ‖baseNextMultiplier c params.rho x multiplier p‖ ≤
        (h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * LALM.linearizationConstant h *
            (params.delta : ℝ) ^ 2) / h.licqModulus := by
    rw [le_div_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)]
    simpa only [mul_comm] using hscaled
  exact hquotient.trans params.parameterBound_le

end LALM.FiniteStopped
