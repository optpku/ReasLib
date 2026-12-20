/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionParameters
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunConstruction
import ReasLib.Analysis.InnerProductSpace.OperatorBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-step bounds for corrected LALM with an explicit gradient

At a regular point, bounds on the supplied gradient and effective multiplier put
the model step within the correction radius. Along admissible segments, the
penalty-scaled constraint-gradient image of the nonlinear correction error is
bounded by the step norm times a prescribed constant. The perturbed stationarity
identity then gives control of the corrected next multiplier and preserves its
norm bound under the stated gradient and radius hypotheses.
-/

public section

open scoped NNReal

namespace LALM.Correction

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- An admissible corrected base step within the step radius bounds the norm of the
constraint-gradient image of its nonlinear correction error scaled by the penalty. -/
theorem normScaledConstraintGradientError_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (x p : EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissible h x p) (hstep : ‖p‖ ≤ params.delta) :
    ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
      params.rho * h.constraintGradientBound * errorFactor h params.delta *
        (params.delta : ℝ) ^ 2 := by
  -- First bound the nonlinear error, then apply the constraint-gradient operator.
  have hx := base_mem_region h x p hadm
  have herror := norm_error_le_factor h params.delta x p hadm hstep
  have hstepSq : ‖p‖ ^ 2 ≤ (params.delta : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg _)).2 hstep
  have herrorFactorNonneg : 0 ≤ errorFactor h params.delta := by
    rw [errorFactor_def, errorConstant_def]
    positivity
  have herrorBound :
      ‖error c x p‖ ≤ errorFactor h params.delta * (params.delta : ℝ) ^ 2 :=
    herror.trans (mul_le_mul_of_nonneg_left hstepSq herrorFactorNonneg)
  have hoperator := h.norm_constraintGradient_le x hx
  have hρ : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  calc
    params.rho * ‖EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
        params.rho *
          (‖EqualityConstrained.constraintGradient c x‖ * ‖error c x p‖) :=
      mul_le_mul_of_nonneg_left
        ((EqualityConstrained.constraintGradient c x).le_opNorm (error c x p)) hρ.le
    _ ≤ params.rho *
        (h.constraintGradientBound *
          (errorFactor h params.delta * (params.delta : ℝ) ^ 2)) := by
      gcongr
    _ = params.rho * h.constraintGradientBound * errorFactor h params.delta *
        (params.delta : ℝ) ^ 2 := by ring

/-- For an admissible corrected base step within the radius, the penalty-scaled
constraint-gradient image of its nonlinear correction error is bounded linearly in the
step norm. -/
lemma normScaledConstraintGradientError_le_mul_norm
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (x p : EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissible h x p) (hstep : ‖p‖ ≤ params.delta) :
    ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
      params.rho * h.constraintGradientBound * errorFactor h params.delta *
        params.delta * ‖p‖ := by
  -- Apply the operator bound to the quadratic corrected error estimate.
  have hx := base_mem_region h x p hadm
  have hoperator := h.norm_constraintGradient_le x hx
  have herror := norm_error_le_factor h params.delta x p hadm hstep
  have happlication :
      ‖EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
        h.constraintGradientBound * ‖error c x p‖ :=
    (EqualityConstrained.constraintGradient c x).le_opNorm (error c x p) |>.trans
      (mul_le_mul_of_nonneg_right hoperator (norm_nonneg _))
  have herrorApplied :
      ‖EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
        h.constraintGradientBound * (errorFactor h params.delta * ‖p‖ ^ 2) :=
    happlication.trans
      (mul_le_mul_of_nonneg_left herror (NNReal.coe_nonneg h.constraintGradientBound))
  -- Use the radius bound on one factor while retaining the other step norm.
  have hstepProduct : ‖p‖ * ‖p‖ ≤ params.delta * ‖p‖ :=
    mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  have hcoefficientNonneg :
      0 ≤ (params.rho : ℝ) * h.constraintGradientBound *
        errorFactor h params.delta := by
    rw [errorFactor_def, errorConstant_def]
    positivity
  have hrho : 0 < (params.rho : ℝ) := params.spec.1.2.2.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrho]
  calc
    params.rho * ‖EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
        params.rho *
          (h.constraintGradientBound * (errorFactor h params.delta * ‖p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left herrorApplied hrho.le
    _ = (params.rho * h.constraintGradientBound * errorFactor h params.delta) *
        (‖p‖ * ‖p‖) := by ring
    _ ≤ (params.rho * h.constraintGradientBound * errorFactor h params.delta) *
        (params.delta * ‖p‖) :=
      mul_le_mul_of_nonneg_left hstepProduct hcoefficientNonneg
    _ = params.rho * h.constraintGradientBound * errorFactor h params.delta *
        params.delta * ‖p‖ := by ring

/-- An admissible minimizing step within the radius and a bounded explicit gradient
control the constraint-gradient image of the corrected next multiplier. -/
theorem normConstraintGradient_nextMultiplier_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (g : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (LALM.stepModelWithGradient c g params.rho params.beta x multiplier)
      Set.univ p)
    (hadm : IsAdmissible h x p) (hstep : ‖p‖ ≤ params.delta)
    (hgradient : ‖g‖ ≤ h.gradientBound) :
    ‖EqualityConstrained.constraintGradient c x
        (nextMultiplier c params.rho x multiplier p)‖ ≤
      h.gradientBound + params.beta * params.delta +
        params.rho * h.constraintGradientBound * errorFactor h params.delta *
          (params.delta : ℝ) ^ 2 := by
  -- Normalize perturbed stationarity, then combine the three norm bounds.
  have hperturbed := perturbedMultiplierIdentityWithGradient
    g params.rho params.beta x multiplier p hp
  have hidentity :
      EqualityConstrained.constraintGradient c x
          (nextMultiplier c params.rho x multiplier p) =
        -g - (params.beta : ℝ) • p +
          (params.rho : ℝ) • EqualityConstrained.constraintGradient c x (error c x p) := by
    linear_combination (norm := module) hperturbed
  have hperturbation := normScaledConstraintGradientError_le h params x p hadm hstep
  have hβ : 0 < (params.beta : ℝ) := params.spec.1.2.1
  rw [hidentity]
  calc
    ‖-g - params.beta • p +
        (params.rho : ℝ) • EqualityConstrained.constraintGradient c x (error c x p)‖ ≤
        ‖-g - params.beta • p‖ +
          ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
            (error c x p)‖ := norm_add_le _ _
    _ ≤ (‖g‖ + params.beta * ‖p‖) +
        ‖(params.rho : ℝ) • EqualityConstrained.constraintGradient c x
          (error c x p)‖ := by
      gcongr
      calc
        ‖-g - (params.beta : ℝ) • p‖ ≤ ‖-g‖ + ‖(params.beta : ℝ) • p‖ :=
          norm_sub_le _ _
        _ = ‖g‖ + params.beta * ‖p‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    _ ≤ h.gradientBound + params.beta * params.delta +
        params.rho * h.constraintGradientBound * errorFactor h params.delta *
          (params.delta : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hstep hβ.le]

/-- At a regular point, bounds on the explicit gradient and effective multiplier
ensure the explicit-gradient model step lies within the prescribed correction radius. -/
theorem norm_modelStep_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hx : x ∈ h.region) (hgradient : ‖g‖ ≤ h.gradientBound)
    (heffective :
      ‖multiplier + (params.rho : ℝ) • c x‖ ≤
        3 * params.multiplierBound) :
    ‖Run.modelStep c params.rho params.beta x g multiplier‖ ≤
      params.delta := by
  let p := Run.modelStep c params.rho params.beta x g multiplier
  have hstationary :
      g + EqualityConstrained.constraintGradient c x
        (multiplier + (params.rho : ℝ) • (c x + fderiv ℝ c x p)) +
        (params.beta : ℝ) • p = 0 :=
    Run.modelStep_optimality c params.rho params.beta x g multiplier
      params.spec.1.2.2.1 params.spec.1.2.1
  have hequation :
      (params.beta : ℝ) • p +
          (params.rho : ℝ) • (fderiv ℝ c x).adjoint (fderiv ℝ c x p) =
        -g - (fderiv ℝ c x).adjoint
          (multiplier + (params.rho : ℝ) • c x) := by
    simp only [EqualityConstrained.constraintGradient_def, smul_add, map_add, map_smul]
      at hstationary ⊢
    linear_combination (norm := module) hstationary
  have hbeta : 0 < (params.beta : ℝ) := params.spec.1.2.1
  have hrho : 0 ≤ (params.rho : ℝ) := params.spec.1.2.2.1.le
  have hestimate := ContinuousLinearMap.norm_le_of_dampedNormalEquation
    (fderiv ℝ c x) hbeta hrho h.licqModulus_pos
    (h.licqLowerBound x hx) p g
    (multiplier + params.rho • c x) hequation
  have hoperatorNorm :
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
    mul_le_mul hoperatorNorm heffective (norm_nonneg _)
      (NNReal.coe_nonneg h.constraintGradientBound)
  have hconstraintTerm :
      ‖ContinuousLinearMap.adjoint (fderiv ℝ c x)‖ *
          ‖multiplier + params.rho • c x‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) ≤
        3 * h.constraintGradientBound * params.multiplierBound /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := by
    rw [div_le_div_iff_of_pos_right hdenom]
    nlinarith
  -- The parameter comparison bound absorbs the two normal-equation terms.
  calc
    ‖Run.modelStep c params.rho params.beta x g multiplier‖ = ‖p‖ := rfl
    _ ≤ ‖g‖ / params.beta +
        ‖ContinuousLinearMap.adjoint (fderiv ℝ c x)‖ *
          ‖multiplier + params.rho • c x‖ /
            (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) := hestimate
    _ ≤ h.gradientBound / params.beta +
        3 * h.constraintGradientBound * params.multiplierBound /
          (params.beta + params.rho * (h.licqModulus : ℝ) ^ 2) :=
      add_le_add hgradientTerm hconstraintTerm
    _ ≤ params.delta := params.comparisonBound_le

/-- With positive penalty and proximal coefficients, the explicit-gradient model step
satisfies the multiplier identity with the penalty-scaled correction error. -/
theorem modelStep_perturbedMultiplierIdentity
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    g + EqualityConstrained.constraintGradient c x
        (nextMultiplier c rho x multiplier
          (Run.modelStep c rho beta x g multiplier)) +
        beta • Run.modelStep c rho beta x g multiplier =
      rho • EqualityConstrained.constraintGradient c x
        (error c x (Run.modelStep c rho beta x g multiplier)) :=
  perturbedMultiplierIdentityWithGradient g rho beta x multiplier
    (Run.modelStep c rho beta x g multiplier)
    (Run.modelStep_minimizes c rho beta x g multiplier hrho hbeta)

/-- An admissible explicit-gradient model step within the prescribed radius preserves
the corrected multiplier bound when the input gradient satisfies its norm bound. -/
theorem norm_nextMultiplier_modelStep_le
    (h : EqualityConstrained.Regularity f c)
    (params : Parameters h x₀ multiplier₀)
    (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hadm : IsAdmissible h x
      (Run.modelStep c params.rho params.beta x g multiplier))
    (hstep : ‖Run.modelStep c params.rho params.beta x g multiplier‖ ≤
      params.delta)
    (hgradient : ‖g‖ ≤ h.gradientBound) :
    ‖nextMultiplier c params.rho x multiplier
        (Run.modelStep c params.rho params.beta x g multiplier)‖ ≤
      params.multiplierBound := by
  let p := Run.modelStep c params.rho params.beta x g multiplier
  have hp := Run.modelStep_minimizes c params.rho params.beta x g multiplier
    params.spec.1.2.2.1 params.spec.1.2.1
  have hnormalBound :=
    normConstraintGradient_nextMultiplier_le h params g x multiplier p hp
      hadm hstep hgradient
  have hx := base_mem_region h x p hadm
  have hlicq := h.licqLowerBound x hx
    (nextMultiplier c params.rho x multiplier p)
  have hscaled :
      (h.licqModulus : ℝ) *
          ‖nextMultiplier c params.rho x multiplier p‖ ≤
        h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2 :=
    hlicq.trans hnormalBound
  have hquotient :
      ‖nextMultiplier c params.rho x multiplier p‖ ≤
        (h.gradientBound + params.beta * params.delta +
          params.rho * h.constraintGradientBound * errorFactor h params.delta *
            (params.delta : ℝ) ^ 2) / h.licqModulus := by
    rw [le_div_iff₀ (NNReal.coe_pos.2 h.licqModulus_pos)]
    simpa only [mul_comm] using hscaled
  exact hquotient.trans params.parameterBound_le

end LALM.Correction

end
