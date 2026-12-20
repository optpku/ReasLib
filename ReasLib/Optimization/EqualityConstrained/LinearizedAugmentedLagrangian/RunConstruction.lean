/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.BaseParameters
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Construction of fixed-penalty LALM runs

Positive penalty and proximal coefficients make the quadratic step operator
positive definite. Its inverse applied to the negative model gradient at zero
gives the unique minimizing step. The explicit-gradient solver is continuous
on regular inputs, and extending it by zero outside this domain gives a globally
measurable solver.

Iterating the minimizing step and updating the multiplier by the penalty-scaled
constraint residual at the new point constructs the infinite deterministic run.
Uniqueness of the step gives uniqueness of the initialized run.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace LALM.Run

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

/-- The linear part of the step-model gradient is a
positive-definite endomorphism when the algorithmic coefficients are positive. -/
@[expose] noncomputable def modelStepOperator
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  beta • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
    rho • (EqualityConstrained.constraintGradient c x).comp (fderiv ℝ c x)

/-- Positive penalty and proximal coefficients make the quadratic model operator
continuously invertible. -/
lemma modelStepOperator_isInvertible
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    (modelStepOperator c rho beta x).IsInvertible := by
  have hinjective : Function.Injective (modelStepOperator c rho beta x) := by
    intro p q hpq
    let v : EuclideanSpace ℝ (Fin n) := p - q
    have hvKernel : modelStepOperator c rho beta x v = 0 := by
      dsimp only [v]
      rw [map_sub, hpq, sub_self]
    have hpair :
        inner ℝ (modelStepOperator c rho beta x v) v =
          beta * ‖v‖ ^ 2 + rho * ‖fderiv ℝ c x v‖ ^ 2 := by
      simp only [modelStepOperator, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        EqualityConstrained.constraintGradient_def]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hsum : beta * ‖v‖ ^ 2 + rho * ‖fderiv ℝ c x v‖ ^ 2 = 0 := by
      rw [← hpair, hvKernel, inner_zero_left]
    have hfirstNonnegative : 0 ≤ beta * ‖v‖ ^ 2 :=
      mul_nonneg hbeta.le (sq_nonneg _)
    have hsecondNonnegative : 0 ≤ rho * ‖fderiv ℝ c x v‖ ^ 2 :=
      mul_nonneg hrho.le (sq_nonneg _)
    have hfirst : beta * ‖v‖ ^ 2 = 0 := by
      linarith
    have hvNorm : ‖v‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hfirst).resolve_left hbeta.ne')
    exact sub_eq_zero.mp (norm_eq_zero.mp hvNorm)
  have hsurjective : Function.Surjective
      (modelStepOperator c rho beta x).toLinearMap :=
    LinearMap.surjective_of_injective
      (f := (modelStepOperator c rho beta x).toLinearMap) hinjective
  let modelEquiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective (modelStepOperator c rho beta x).toLinearMap
      ⟨hinjective, hsurjective⟩
  refine ⟨modelEquiv.toContinuousLinearEquiv, ?_⟩
  ext p
  rfl

/-- The explicit-gradient model step applies the inverse of the model operator
to the negative gradient of the quadratic model at zero. -/
@[expose] noncomputable def modelStep
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (modelStepOperator c rho beta x).inverse
    (-(g + EqualityConstrained.constraintGradient c x
      (multiplier + rho • c x)))

/-- The canonical deterministic step solves the
positive-definite first-order equation of the quadratic model. -/
private noncomputable def canonicalDeterministicStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  modelStep c rho beta x (gradient f x) multiplier

/-- The canonical deterministic step satisfies the
explicit first-order stationarity equation. -/
private lemma canonicalDeterministicStep_stationarity
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho •
          (c x + fderiv ℝ c x
            (canonicalDeterministicStep f c rho beta x multiplier))) +
      beta • canonicalDeterministicStep f c rho beta x multiplier = 0 := by
  let p := canonicalDeterministicStep f c rho beta x multiplier
  have hoperator : modelStepOperator c rho beta x p =
      -(gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho • c x)) := by
    have hinverse :=
      ((modelStepOperator_isInvertible c rho beta x hrho hbeta).inverse_apply_eq).1
        (rfl : p = p)
    exact hinverse.symm
  simp only [modelStepOperator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add,
    map_smul] at hoperator ⊢
  linear_combination (norm := module) hoperator

/-- At a stationary step, the quadratic model increase
is the sum of its penalty and proximal quadratic forms. -/
private lemma stepModel_sub_stepModel_eq_of_gradient_eq_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p q : EuclideanSpace ℝ (Fin n))
    (hstationary : gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p = 0) :
    stepModel f c rho beta x multiplier q -
        stepModel f c rho beta x multiplier p =
      (rho / 2) * ‖fderiv ℝ c x (q - p)‖ ^ 2 +
        (beta / 2) * ‖q - p‖ ^ 2 := by
  have hq : q = p + (q - p) := by module
  have hconstraint :
      c x + fderiv ℝ c x q =
        (c x + fderiv ℝ c x p) + fderiv ℝ c x (q - p) := by
    rw [hq, map_add]
    simp only [add_sub_cancel_left]
    abel
  have hobjective :
      ⟪gradient f x, q⟫_ℝ =
        ⟪gradient f x, p⟫_ℝ + ⟪gradient f x, q - p⟫_ℝ := by
    rw [hq, inner_add_right]
    simp only [add_sub_cancel_left]
  have hmultiplier :
      ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ =
        ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
          ⟪multiplier, fderiv ℝ c x (q - p)⟫_ℝ := by
    rw [hconstraint, inner_add_right]
  have hpenalty :
      ‖c x + fderiv ℝ c x q‖ ^ 2 =
        ‖c x + fderiv ℝ c x p‖ ^ 2 +
          2 * ⟪c x + fderiv ℝ c x p, fderiv ℝ c x (q - p)⟫_ℝ +
            ‖fderiv ℝ c x (q - p)‖ ^ 2 := by
    rw [hconstraint, norm_add_sq_real]
  have hproximal :
      ‖q‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
    rw [hq, norm_add_sq_real]
    simp only [add_sub_cancel_left]
  have hstationaryInner := congrArg (fun v ↦ ⟪v, q - p⟫_ℝ) hstationary
  simp only [inner_add_left, inner_smul_left,
    EqualityConstrained.constraintGradient_def,
    ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
    starRingEnd_apply, star_trivial] at hstationaryInner
  rw [stepModel_def, stepModel_def, hobjective, hmultiplier, hpenalty, hproximal,
    inner_add_left]
  linear_combination hstationaryInner

/-- The canonical deterministic step globally
minimizes its quadratic model. -/
private lemma canonicalDeterministicStep_minimizes
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    IsMinOn (stepModel f c rho beta x multiplier) Set.univ
      (canonicalDeterministicStep f c rho beta x multiplier) := by
  intro q hq
  have hdifference := stepModel_sub_stepModel_eq_of_gradient_eq_zero f c rho beta x
    multiplier (canonicalDeterministicStep f c rho beta x multiplier) q
    (canonicalDeterministicStep_stationarity f c rho beta x multiplier hrho hbeta)
  have hpenalty : 0 ≤ (rho / 2) *
      ‖fderiv ℝ c x (q - canonicalDeterministicStep f c rho beta x multiplier)‖ ^ 2 :=
    mul_nonneg (div_nonneg hrho.le (by norm_num)) (sq_nonneg _)
  have hproximal : 0 ≤ (beta / 2) *
      ‖q - canonicalDeterministicStep f c rho beta x multiplier‖ ^ 2 :=
    mul_nonneg (div_nonneg hbeta.le (by norm_num)) (sq_nonneg _)
  have hdifferenceNonnegative : 0 ≤
      stepModel f c rho beta x multiplier q -
        stepModel f c rho beta x multiplier
          (canonicalDeterministicStep f c rho beta x multiplier) := by
    rw [hdifference]
    exact add_nonneg hpenalty hproximal
  exact sub_nonneg.mp hdifferenceNonnegative

/-- The positive-penalty quadratic NR-LALM step model has exactly one global
minimizer. -/
theorem existsUniqueStepModelMinimizer
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    ∃! p : EuclideanSpace ℝ (Fin n),
      IsMinOn (stepModel f c rho beta x multiplier) Set.univ p := by
  let p := canonicalDeterministicStep f c rho beta x multiplier
  have hp : IsMinOn (stepModel f c rho beta x multiplier) Set.univ p :=
    canonicalDeterministicStep_minimizes f c rho beta x multiplier hrho hbeta
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hqzero := stepModelGradient_eq_zero_of_minimizes
    f c rho beta x multiplier q hq
  have hpzero := stepModelGradient_eq_zero_of_minimizes
    f c rho beta x multiplier p hp
  have hpair := stepModelGradientPairing f c rho beta x multiplier q p
  rw [hqzero, hpzero, sub_self, inner_zero_left] at hpair
  have hpenaltyNonnegative :
      0 ≤ rho * ‖fderiv ℝ c x (q - p)‖ ^ 2 :=
    mul_nonneg hrho.le (sq_nonneg _)
  have hproximalZero : beta * ‖q - p‖ ^ 2 = 0 := by
    nlinarith
  have hstepNormSq : ‖q - p‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hproximalZero).resolve_left hbeta.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hstepNormSq))

/-- The derivative of the explicit-gradient model is
represented by its first-order normal-equation vector. -/
private lemma hasFDerivAtExplicitGradientModel
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (rho beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stepModelWithGradient c g rho beta x multiplier)
      (innerSL ℝ (g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p)) p := by
  have haffine : HasFDerivAt
      (fun q ↦ c x + fderiv ℝ c x q) (fderiv ℝ c x) p := by
    fun_prop
  have hobjective : HasFDerivAt
      (fun q ↦ ⟪g, q⟫_ℝ) (innerSL ℝ g) p := by
    simpa only [coe_innerSL_apply] using (innerSL ℝ g).hasFDerivAt
  have hmultiplier : HasFDerivAt
      (fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ)
      (innerSL ℝ (EqualityConstrained.constraintGradient c x multiplier)) p := by
    simpa only [Function.comp_def, innerSL_apply_apply,
      EqualityConstrained.constraintGradient_def,
      ContinuousLinearMap.innerSL_apply_comp] using
        (innerSL ℝ multiplier).hasFDerivAt.comp p haffine
  have hpenalty : HasFDerivAt
      (fun q ↦ (rho / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2)
      ((rho / 2) • 2 • innerSL ℝ (EqualityConstrained.constraintGradient c x
        (c x + fderiv ℝ c x p))) p := by
    simpa only [EqualityConstrained.constraintGradient_def,
      ContinuousLinearMap.innerSL_apply_comp] using
        haffine.norm_sq.const_mul (rho / 2)
  have hproximal : HasFDerivAt (fun q ↦ (beta / 2) * ‖q‖ ^ 2)
      ((beta / 2) • 2 • innerSL ℝ p) p := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id p).norm_sq.const_mul (beta / 2)
  let modelDerivative : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ((innerSL ℝ g +
        innerSL ℝ (EqualityConstrained.constraintGradient c x multiplier)) +
      ((rho / 2) • (2 • innerSL ℝ (EqualityConstrained.constraintGradient c x
        (c x + fderiv ℝ c x p))))) + ((beta / 2) • (2 • innerSL ℝ p))
  have hsum : HasFDerivAt
      ((((fun q ↦ ⟪g, q⟫_ℝ) +
          fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ) +
          fun q ↦ (rho / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2) +
        fun q ↦ (beta / 2) * ‖q‖ ^ 2) modelDerivative p := by
    simpa only [modelDerivative] using
      ((hobjective.add hmultiplier).add hpenalty).add hproximal
  have hderivativeEq : modelDerivative =
      innerSL ℝ (g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p) := by
    ext v
    simp only [map_add, map_smul, innerSL_apply_apply, add_apply, smul_apply,
      EqualityConstrained.constraintGradient_def, modelDerivative]
    ring
  have hfunctions : stepModelWithGradient c g rho beta x multiplier =ᶠ[nhds p]
      ((((fun q ↦ ⟪g, q⟫_ℝ) +
          fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ) +
          fun q ↦ (rho / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2) +
        fun q ↦ (beta / 2) * ‖q‖ ^ 2) := by
    filter_upwards with q
    exact stepModelWithGradient_def c g rho beta x multiplier q
  exact (hsum.congr_of_eventuallyEq hfunctions).congr_fderiv hderivativeEq

/-- A minimizer of the explicit-gradient model
satisfies its first-order normal equation. -/
private lemma explicitGradientModelOptimality
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (rho beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (stepModelWithGradient c g rho beta x multiplier) Set.univ p) :
    g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p = 0 := by
  have hderiv : innerSL ℝ (g + EqualityConstrained.constraintGradient c x
      (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p) = 0 :=
    (hp.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasFDerivAtExplicitGradientModel c g rho beta x multiplier p)
  have hnormSq :
      ‖g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p‖ ^ 2 = 0 := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] using
      congrArg (fun A ↦ A (g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • (c x + fderiv ℝ c x p)) + beta • p)) hderiv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormSq)

/-- Every minimizer of the explicit-gradient model is
the canonical inverse-based model step. -/
lemma modelStep_eq_of_minimizes
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) (hrho : 0 < rho) (hbeta : 0 < beta)
    (hp : IsMinOn (stepModelWithGradient c g rho beta x multiplier)
      Set.univ p) :
    modelStep c rho beta x g multiplier = p := by
  have hoptimal := explicitGradientModelOptimality
    c g rho beta x multiplier p hp
  have hsum :
      (g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • c x)) + modelStepOperator c rho beta x p = 0 := by
    simp only [modelStepOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul] at hoptimal ⊢
    linear_combination (norm := module) hoptimal
  have hoperator : modelStepOperator c rho beta x p =
      -(g + EqualityConstrained.constraintGradient c x
        (multiplier + rho • c x)) :=
    eq_neg_of_add_eq_zero_right hsum
  unfold modelStep
  exact ((modelStepOperator_isInvertible c rho beta x hrho hbeta).inverse_apply_eq).2
    hoperator.symm

/-- The canonical explicit-gradient step globally
minimizes its quadratic model. -/
lemma modelStep_minimizes
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    IsMinOn (stepModelWithGradient c g rho beta x multiplier) Set.univ
      (modelStep c rho beta x g multiplier) := by
  let linearObjective : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ inner ℝ g y
  have hlinearDerivative :
      HasFDerivAt linearObjective (innerSL ℝ g) x := by
    simpa only [linearObjective, coe_innerSL_apply] using
      (innerSL ℝ g).hasFDerivAt
  have hlinearGradient : HasGradientAt linearObjective g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hlinearDerivative
  have hgradient : gradient linearObjective x = g := hlinearGradient.gradient
  have hmodels :
      stepModel linearObjective c rho beta x multiplier =
        stepModelWithGradient c g rho beta x multiplier := by
    funext q
    rw [stepModel_eq_stepModelWithGradient, hgradient]
  obtain ⟨p, hp, _⟩ := LALM.Run.existsUniqueStepModelMinimizer
    linearObjective c rho beta x multiplier hrho hbeta
  have hpExplicit :
      IsMinOn (stepModelWithGradient c g rho beta x multiplier) Set.univ p := by
    simpa only [← hmodels] using hp
  have hcanonical : modelStep c rho beta x g multiplier = p :=
    modelStep_eq_of_minimizes c rho beta x g multiplier p
      hrho hbeta hpExplicit
  simpa only [hcanonical] using hpExplicit

/-- Model inputs whose current point lies in the
regularity region. -/
@[expose] def modelStepRegularityDomain (h : EqualityConstrained.Regularity f c) :
    Set (EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  {z | z.1 ∈ h.region}

/-- Membership in the model-step regularity domain is
exactly regularity of the current point. -/
theorem mem_modelStepRegularityDomain_iff
    (h : EqualityConstrained.Regularity f c)
    (z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    z ∈ modelStepRegularityDomain h ↔ z.1 ∈ h.region := Iff.rfl

/-- The base model-step regularity domain is open. -/
theorem isOpen_modelStepRegularityDomain
    (h : EqualityConstrained.Regularity f c) :
    IsOpen (modelStepRegularityDomain h) :=
  h.isOpen_region.preimage continuous_fst

/-- For positive penalty and proximal coefficients, the explicit-gradient model step
is continuous on inputs whose current point lies in the regularity region. -/
theorem continuousOn_modelStep
    (h : EqualityConstrained.Regularity f c)
    (rho beta : ℝ) (hrho : 0 < rho) (hbeta : 0 < beta) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      modelStep c rho beta z.1 z.2.1 z.2.2)
      (modelStepRegularityDomain h) := by
  intro z hz
  change z.1 ∈ h.region at hz
  have hConstraintFDeriv : ContinuousAt (fderiv ℝ c) z.1 :=
    h.continuousOn_constraintFDeriv.continuousAt
      (h.isOpen_region.mem_nhds hz)
  have hConstraintGradient :
      ContinuousAt (EqualityConstrained.constraintGradient c) z.1 :=
    h.continuousAt_constraintGradient hz
  have hConstraint : ContinuousAt c z.1 :=
    h.continuousAt_constraint hz
  have hOperator : ContinuousAt (fun x ↦ modelStepOperator c rho beta x) z.1 := by
    unfold modelStepOperator
    exact (ContinuousAt.const_smul continuousAt_const beta).add
      (ContinuousAt.const_smul
        (hConstraintGradient.clm_comp hConstraintFDeriv) rho)
  have hInverse : ContinuousAt
      (fun x ↦ (modelStepOperator c rho beta x).inverse) z.1 :=
    ((modelStepOperator_isInvertible c rho beta z.1 hrho hbeta
      |>.contDiffAt_map_inverse (n := 0)).continuousAt.comp hOperator)
  have hRight : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      -(z.2.1 + EqualityConstrained.constraintGradient c z.1
        (z.2.2 + rho • c z.1))) z := by
    exact (continuous_fst.continuousAt.comp continuous_snd.continuousAt).add
      ((hConstraintGradient.comp continuous_fst.continuousAt).clm_apply
        ((continuous_snd.continuousAt.comp continuous_snd.continuousAt).add
          (ContinuousAt.const_smul
            (hConstraint.comp continuous_fst.continuousAt) rho))) |>.neg
  unfold modelStep
  exact ((hInverse.comp continuous_fst.continuousAt).clm_apply hRight).continuousWithinAt

/-- The explicit-gradient model solver on regular inputs, extended by zero
when the current point lies outside the regularity region. -/
@[expose] noncomputable def modelStepExtension
    (h : EqualityConstrained.Regularity f c) (rho beta : ℝ) :
    EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n) :=
  @Set.piecewise _ _ (modelStepRegularityDomain h)
    (fun z ↦ modelStep c rho beta z.1 z.2.1 z.2.2) (fun _ ↦ 0)
    (fun z ↦ Classical.propDecidable (z ∈ modelStepRegularityDomain h))

/-- The extended solver agrees with the canonical
base solver at every regular current point. -/
theorem modelStepExtension_eq
    (h : EqualityConstrained.Regularity f c) (rho beta : ℝ)
    {z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.1 ∈ h.region) :
    modelStepExtension h rho beta z =
      modelStep c rho beta z.1 z.2.1 z.2.2 := by
  classical
  have hzDomain := (mem_modelStepRegularityDomain_iff h z).2 hz
  simp only [modelStepExtension, Set.piecewise, ite_eq_left hzDomain]

/-- For positive penalty and proximal coefficients, the zero-extended
explicit-gradient model solver is globally measurable. -/
theorem measurable_modelStepExtension
    (h : EqualityConstrained.Regularity f c) (rho beta : ℝ)
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    Measurable (modelStepExtension h rho beta) := by
  classical
  simpa only [modelStepExtension] using
    (continuousOn_modelStep h rho beta hrho hbeta).measurable_piecewise
      continuous_const.continuousOn
      (isOpen_modelStepRegularityDomain h).measurableSet

/-- For positive penalty and proximal coefficients, the explicit-gradient model step
satisfies the first-order stationarity equation. -/
theorem modelStep_optimality
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x g : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    g + EqualityConstrained.constraintGradient c x
        (multiplier + rho •
          (c x + fderiv ℝ c x (modelStep c rho beta x g multiplier))) +
        beta • modelStep c rho beta x g multiplier = 0 :=
  LALM.stepModelWithGradientOptimality c g rho beta x multiplier
    (modelStep c rho beta x g multiplier)
    (modelStep_minimizes c rho beta x g multiplier hrho hbeta)

/-- The canonical model step depends measurably on its
point, gradient estimate, and multiplier. -/
lemma measurable_modelStep
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (rho beta : ℝ)
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    Measurable (fun z : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      modelStep c rho beta z.1 z.2.1 z.2.2) := by
  have horderNe : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp
  have hfderivContinuous : Continuous (fderiv ℝ c) :=
    hc.continuous_fderiv horderNe
  have hconstraintGradientContinuous :
      Continuous (EqualityConstrained.constraintGradient c) :=
    ContinuousLinearMap.adjoint.continuous.comp hfderivContinuous
  have hoperatorContinuous :
      Continuous (fun x ↦ modelStepOperator c rho beta x) := by
    unfold modelStepOperator
    exact (Continuous.const_smul continuous_const beta).add
      (Continuous.const_smul
        (hconstraintGradientContinuous.clm_comp hfderivContinuous) rho)
  have hinverseContinuous : Continuous
      (fun x ↦ (modelStepOperator c rho beta x).inverse) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((modelStepOperator_isInvertible c rho beta x hrho hbeta)
      |>.contDiffAt_map_inverse (n := 0)).continuousAt.comp
        hoperatorContinuous.continuousAt
  have hrhsContinuous : Continuous (fun z : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      -(z.2.1 + EqualityConstrained.constraintGradient c z.1
        (z.2.2 + rho • c z.1))) := by
    exact (continuous_fst.comp continuous_snd).add
      ((hconstraintGradientContinuous.comp continuous_fst).clm_apply
        ((continuous_snd.comp continuous_snd).add
          (Continuous.const_smul (hc.continuous.comp continuous_fst) rho))) |>.neg
  unfold modelStep
  exact ((hinverseContinuous.comp continuous_fst).clm_apply
    hrhsContinuous).measurable

/-- A fixed-penalty NR-LALM transition adds the inverse-defined step to the primal
point and adds the penalty-scaled constraint residual at the updated point to the multiplier. -/
private noncomputable def canonicalDeterministicTransition
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let step := canonicalDeterministicStep f c rho beta state.1 state.2
  let nextPoint := state.1 + step
  (nextPoint, state.2 + rho • c nextPoint)

/-- Construct the infinite fixed-penalty NR-LALM run by iterating the minimizing
quadratic step and updating the multiplier at the new primal point. -/
noncomputable def ofPositiveParameters
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (hrho : 0 < rho) (hbeta : 0 < beta) :
    Run f c rho beta x₀ multiplier₀ := by
  let transition := canonicalDeterministicTransition f c
    rho beta
  let state : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun k ↦ transition^[k] (x₀, multiplier₀)
  let point : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (state k).1
  let multiplier : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (state k).2
  let step : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    canonicalDeterministicStep f c rho beta (point k) (multiplier k)
  have hstateZero : state 0 = (x₀, multiplier₀) := by
    simp only [state, Function.iterate_zero_apply]
  have hstateSucc (k : ℕ) : state (k + 1) = transition (state k) := by
    simp only [state, Function.iterate_succ_apply']
  refine Run.ofSequences f c rho beta x₀ multiplier₀
    hrho hbeta point multiplier step ?_ ?_ ?_ ?_ ?_
  · simpa only [point] using congrArg Prod.fst hstateZero
  · simpa only [multiplier] using congrArg Prod.snd hstateZero
  · intro k
    simpa only [step] using canonicalDeterministicStep_minimizes f c
      rho beta (point k) (multiplier k)
      hrho hbeta
  · intro k
    have hnext := congrArg Prod.fst (hstateSucc k)
    simpa only [point, step, transition, canonicalDeterministicTransition] using hnext
  · intro k
    have hnext := congrArg Prod.snd (hstateSucc k)
    have hpointNext := congrArg Prod.fst (hstateSucc k)
    simp only [transition, canonicalDeterministicTransition] at hnext hpointNext
    rw [← hpointNext] at hnext
    simpa only [point, multiplier] using hnext

/-- Initialized admissible parameters give an infinite fixed-penalty NR-LALM run. -/
theorem baseNonempty (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀) :
    Nonempty (Run f c params.rho params.beta x₀ multiplier₀) :=
  ⟨ofPositiveParameters f c params.rho params.beta x₀ multiplier₀
    params.spec.1.2.2.1 params.spec.1.2.1⟩

/-- For initialized admissible parameters there is exactly one infinite fixed-penalty
NR-LALM run starting at the specified point and multiplier. -/
theorem baseExistsUnique (h : EqualityConstrained.Regularity f c)
    (params : _root_.LALM.Parameters h x₀ multiplier₀) :
    ∃! run : Run f c params.rho params.beta x₀ multiplier₀, run.point 0 = x₀ := by
  obtain ⟨run⟩ := baseNonempty h params
  exact ⟨run, run.point_zero, fun other _ ↦ eq other run⟩

end LALM.Run

end
