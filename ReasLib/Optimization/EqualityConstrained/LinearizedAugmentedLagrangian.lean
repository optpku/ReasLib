/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Duality.AugmentedLagrangian
public import ReasLib.Optimization.EqualityConstrained.Regularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized augmented Lagrangian step models

The quadratic step model uses a linear objective term, an affine
approximation to the constraint residual, a squared-residual penalty,
and a proximal term. The module computes the gradient and proves the
first-order equation and a model decrease identity at a minimizing step.
For a nonnegative penalty and positive proximal weight, the zero-step
gradient controls the norm of a minimizing step.

The fixed-penalty augmented Lagrangian with a Euclidean vector multiplier
agrees with the continuous-dual formulation. A positive penalty and a
bound on the multiplier norm yield a lower bound on the regularity region.
-/

public section

open scoped InnerProductSpace

namespace LALM

variable {n m : ℕ}

/-- The quadratic objective in the displacement for a fixed-penalty linearized augmented
Lagrangian step. It uses the objective gradient and the linearized constraint residual,
with a proximal term weighted by `β / 2`. -/
@[expose] noncomputable def stepModel
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient f x, p⟫_ℝ + ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
    (ρ / 2) * ‖c x + fderiv ℝ c x p‖ ^ 2 + (β / 2) * ‖p‖ ^ 2

/-- The LALM step model has the objective-gradient, linearized-constraint, penalty,
and proximal terms from its defining quadratic formula. -/
theorem stepModel_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) :
    stepModel f c ρ β x multiplier p =
      ⟪gradient f x, p⟫_ℝ + ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
        (ρ / 2) * ‖c x + fderiv ℝ c x p‖ ^ 2 + (β / 2) * ‖p‖ ^ 2 := rfl

/-- The LALM quadratic step model with an explicit objective-gradient vector. -/
@[expose] noncomputable def stepModelWithGradient
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪g, p⟫_ℝ + ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
    (ρ / 2) * ‖c x + fderiv ℝ c x p‖ ^ 2 + (β / 2) * ‖p‖ ^ 2

/-- The explicit-gradient step model has the objective-gradient,
linearized-constraint, penalty, and proximal terms. -/
theorem stepModelWithGradient_def
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    stepModelWithGradient c g ρ β x multiplier p =
      ⟪g, p⟫_ℝ + ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
        (ρ / 2) * ‖c x + fderiv ℝ c x p‖ ^ 2 + (β / 2) * ‖p‖ ^ 2 := rfl

/-- Supplying the deterministic objective gradient recovers the original NR-LALM
step model. -/
theorem stepModel_eq_stepModelWithGradient
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) :
    stepModel f c ρ β x multiplier p =
      stepModelWithGradient c (gradient f x) ρ β x multiplier p := rfl

/-- The derivative of the explicit-gradient step model
is represented by its canonical first-order vector. -/
theorem hasFDerivAt_stepModelWithGradient
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stepModelWithGradient c g ρ β x multiplier)
      (innerSL ℝ (g + EqualityConstrained.constraintGradient c x
        (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p)) p := by
  -- Differentiate the affine constraint model and reuse it in both quadratic terms.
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
      (fun q ↦ (ρ / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2)
      ((ρ / 2) • 2 • innerSL ℝ (EqualityConstrained.constraintGradient c x
        (c x + fderiv ℝ c x p))) p := by
    simpa only [EqualityConstrained.constraintGradient_def,
      ContinuousLinearMap.innerSL_apply_comp] using
        haffine.norm_sq.const_mul (ρ / 2)
  have hproximal : HasFDerivAt (fun q ↦ (β / 2) * ‖q‖ ^ 2)
      ((β / 2) • 2 • innerSL ℝ p) p := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id p).norm_sq.const_mul (β / 2)
  -- Collect the four derivatives into the visible first-order normal form.
  let modelDerivative : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ((innerSL ℝ g +
        innerSL ℝ (EqualityConstrained.constraintGradient c x multiplier)) +
      ((ρ / 2) • (2 • innerSL ℝ (EqualityConstrained.constraintGradient c x
        (c x + fderiv ℝ c x p))))) + ((β / 2) • (2 • innerSL ℝ p))
  have hsum : HasFDerivAt
      ((((fun q ↦ ⟪g, q⟫_ℝ) +
          fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ) +
          fun q ↦ (ρ / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2) +
        fun q ↦ (β / 2) * ‖q‖ ^ 2) modelDerivative p := by
    simpa only [modelDerivative] using
      ((hobjective.add hmultiplier).add hpenalty).add hproximal
  have hderivativeEq : modelDerivative =
      innerSL ℝ (g + EqualityConstrained.constraintGradient c x
        (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p) := by
    ext v
    simp only [map_add, map_smul, innerSL_apply_apply, add_apply, smul_apply,
      EqualityConstrained.constraintGradient_def, modelDerivative]
    ring
  have hfunctions : stepModelWithGradient c g ρ β x multiplier =ᶠ[nhds p]
      ((((fun q ↦ ⟪g, q⟫_ℝ) +
          fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ) +
          fun q ↦ (ρ / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2) +
        fun q ↦ (β / 2) * ‖q‖ ^ 2) := by
    filter_upwards with q
    exact stepModelWithGradient_def c g ρ β x multiplier q
  exact (hsum.congr_of_eventuallyEq hfunctions).congr_fderiv hderivativeEq

/-- A minimizer of the explicit-gradient step model
satisfies its canonical first-order equation. -/
theorem stepModelWithGradientOptimality
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n)) (ρ β : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (stepModelWithGradient c g ρ β x multiplier) Set.univ p) :
    g + EqualityConstrained.constraintGradient c x
        (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p = 0 := by
  -- Fermat's rule annihilates the explicit derivative computed above.
  have hderiv : innerSL ℝ (g + EqualityConstrained.constraintGradient c x
      (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p) = 0 :=
    (hp.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasFDerivAt_stepModelWithGradient c g ρ β x multiplier p)
  have hnormSq :
      ‖g + EqualityConstrained.constraintGradient c x
        (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p‖ ^ 2 = 0 := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] using
      congrArg (fun A ↦ A (g + EqualityConstrained.constraintGradient c x
        (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p)) hderiv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormSq)

/-- At a minimizer of the explicit-gradient step model, the linearized
augmented-Lagrangian core changes by the negative proximal coefficient times the squared
step norm minus half the penalty times the squared linearized constraint displacement. -/
theorem stepModelCoreChange_eq_of_minimizes
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (g : EuclideanSpace ℝ (Fin n)) (rho beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lambda : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (LALM.stepModelWithGradient c g rho beta x lambda) Set.univ p) :
    ⟪g, p⟫_ℝ + ⟪lambda, fderiv ℝ c x p⟫_ℝ +
        (rho / 2) * (‖c x + fderiv ℝ c x p‖ ^ 2 - ‖c x‖ ^ 2) =
      -beta * ‖p‖ ^ 2 - (rho / 2) * ‖fderiv ℝ c x p‖ ^ 2 := by
  -- Pair the explicit-gradient stationarity equation with the minimizing step.
  have hfirstOrder := LALM.stepModelWithGradientOptimality c g rho beta x lambda p hp
  have hoptimal := congrArg (fun v ↦ ⟪v, p⟫_ℝ) hfirstOrder
  simp only [EqualityConstrained.constraintGradient_def, ContinuousLinearMap.adjoint_inner_left,
    inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, inner_zero_left] at hoptimal
  rw [norm_add_sq_real]
  nlinarith only [hoptimal]

/-- The gradient of the quadratic step model with respect
to its step argument. -/
@[expose] noncomputable def stepModelGradient
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient f x + EqualityConstrained.constraintGradient c x
    (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p

/-- At the zero step, the model gradient is the objective gradient plus the adjoint
constraint derivative applied to the multiplier plus the weighted constraint value. -/
lemma stepModelGradient_zero_eq
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    stepModelGradient f c rho beta x multiplier 0 =
      gradient f x + EqualityConstrained.constraintGradient c x
        (multiplier + rho • c x) := by
  simp only [stepModelGradient, map_zero, add_zero, smul_zero]

/-- The Fréchet derivative of the quadratic step model
is represented by its step gradient. -/
lemma hasFDerivAt_stepModel
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stepModel f c ρ β x multiplier)
      (innerSL ℝ (stepModelGradient f c ρ β x multiplier p)) p :=
  hasFDerivAt_stepModelWithGradient c (gradient f x) ρ β x multiplier p

/-- Every global minimizer of the quadratic step model
has zero step gradient. -/
lemma stepModelGradient_eq_zero_of_minimizes
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (stepModel f c ρ β x multiplier) Set.univ p) :
    stepModelGradient f c ρ β x multiplier p = 0 :=
  stepModelWithGradientOptimality c (gradient f x) ρ β x multiplier p hp

/-- Differences of step-model gradients pair with step
differences as the sum of the penalty and proximal quadratic forms. -/
lemma stepModelGradientPairing
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p q : EuclideanSpace ℝ (Fin n)) :
    ⟪stepModelGradient f c ρ β x multiplier p -
        stepModelGradient f c ρ β x multiplier q, p - q⟫_ℝ =
      ρ * ‖fderiv ℝ c x (p - q)‖ ^ 2 + β * ‖p - q‖ ^ 2 := by
  -- Linearity cancels the constant gradient terms and exposes two self-pairings.
  have hgradientDiff :
      stepModelGradient f c ρ β x multiplier p -
          stepModelGradient f c ρ β x multiplier q =
        ρ • EqualityConstrained.constraintGradient c x (fderiv ℝ c x (p - q)) +
          β • (p - q) := by
    simp only [stepModelGradient, map_add, map_sub, map_smul]
    module
  rw [hgradientDiff, inner_add_left, inner_smul_left, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]

/-- For a nonnegative penalty and positive proximal weight, a global minimizer of the
quadratic step model has norm bounded by the zero-step gradient norm divided by the
proximal weight. -/
lemma norm_minimizer_le_inv_mul_norm_stepModelGradient_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (rho beta : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n))
    (h_rho : 0 ≤ rho) (h_beta : 0 < beta)
    (h_minimizes : IsMinOn (stepModel f c rho beta x multiplier) Set.univ q) :
    ‖q‖ ≤ beta⁻¹ * ‖stepModelGradient f c rho beta x multiplier 0‖ := by
  -- Stationarity at the minimizer turns the gradient-pairing identity into a
  -- coercive estimate for the proximal quadratic term.
  have h_zero := stepModelGradient_eq_zero_of_minimizes
    f c rho beta x multiplier q h_minimizes
  have h_pairing := stepModelGradientPairing
    f c rho beta x multiplier q 0
  have h_coercive :
      beta * ‖q‖ ^ 2 ≤
        ‖stepModelGradient f c rho beta x multiplier 0‖ * ‖q‖ := by
    calc
      beta * ‖q‖ ^ 2 ≤
          rho * ‖fderiv ℝ c x (q - 0)‖ ^ 2 + beta * ‖q - 0‖ ^ 2 := by
        simp only [sub_zero]
        nlinarith [mul_nonneg h_rho (sq_nonneg ‖fderiv ℝ c x q‖)]
      _ = ⟪stepModelGradient f c rho beta x multiplier q -
            stepModelGradient f c rho beta x multiplier 0, q - 0⟫_ℝ :=
        h_pairing.symm
      _ ≤ ‖stepModelGradient f c rho beta x multiplier 0‖ * ‖q‖ := by
        rw [h_zero, zero_sub, sub_zero]
        simpa only [norm_neg] using
          real_inner_le_norm (-stepModelGradient f c rho beta x multiplier 0) q
  -- Cancel the step norm when it is nonzero; the zero case is immediate.
  by_cases hq : ‖q‖ = 0
  · rw [hq]
    exact mul_nonneg (inv_nonneg.mpr h_beta.le) (norm_nonneg _)
  · rw [le_inv_mul_iff₀ h_beta]
    have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq)
    nlinarith [h_coercive]

/-- The fixed-penalty augmented Lagrangian for an equality-constrained problem with a
Euclidean vector multiplier. It pairs the multiplier with the constraint residual and
penalizes the squared residual norm with weight `ρ / 2`. -/
@[expose] noncomputable def augmentedLagrangian
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪multiplier, c x⟫_ℝ + (ρ / 2) * ‖c x‖ ^ 2

@[inherit_doc augmentedLagrangian]
scoped[LALM] notation "ℒ[" f ", " c "; " ρ "](" x ", " multiplier ")" =>
  augmentedLagrangian f c ρ x multiplier

open scoped LALM

/-- The augmented Lagrangian is the objective plus the multiplier pairing and
quadratic constraint penalty. -/
theorem augmentedLagrangian_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    ℒ[f, c; ρ](x, multiplier) =
      f x + ⟪multiplier, c x⟫_ℝ + (ρ / 2) * ‖c x‖ ^ 2 := rfl

/-- With positive penalty and a bounded multiplier, the augmented Lagrangian on the
regularity region is bounded below by the objective lower bound minus the squared
multiplier bound divided by twice the penalty. -/
lemma augmentedLagrangian_lowerBound
    (h : EqualityConstrained.Regularity f c) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (B : ℝ)
    (hrho : 0 < rho) (hx : x ∈ h.region)
    (hmultiplier : ‖multiplier‖ ≤ B) (hB : 0 ≤ B) :
    h.objectiveLower - B ^ 2 / (2 * rho) ≤
      ℒ[f, c; rho](x, multiplier) := by
  -- Cauchy–Schwarz controls the possibly negative multiplier pairing.
  have hinner : -(‖multiplier‖ * ‖c x‖) ≤ ⟪multiplier, c x⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm multiplier (c x))
  -- Young's inequality completes the square against the quadratic penalty.
  have hyoung :
      2 * ‖c x‖ * ‖multiplier‖ ≤
        rho * ‖c x‖ ^ 2 + rho⁻¹ * ‖multiplier‖ ^ 2 :=
    two_mul_le_add_mul_sq hrho
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hyoungDivided := div_le_div_of_nonneg_right hyoung htwoNonneg
  have hyoungHalf :
      ‖multiplier‖ * ‖c x‖ ≤
        rho / 2 * ‖c x‖ ^ 2 + ‖multiplier‖ ^ 2 / (2 * rho) := by
    calc
      ‖multiplier‖ * ‖c x‖ = (2 * ‖c x‖ * ‖multiplier‖) / 2 := by ring
      _ ≤ (rho * ‖c x‖ ^ 2 + rho⁻¹ * ‖multiplier‖ ^ 2) / 2 :=
        hyoungDivided
      _ = rho / 2 * ‖c x‖ ^ 2 + ‖multiplier‖ ^ 2 / (2 * rho) := by
        field_simp [hrho.ne']
  have hmultiplierSq : ‖multiplier‖ ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (norm_nonneg multiplier) hB).2 hmultiplier
  have htwoRhoPos : 0 < 2 * rho := by positivity
  have hdiv :
      ‖multiplier‖ ^ 2 / (2 * rho) ≤ B ^ 2 / (2 * rho) :=
    (div_le_div_iff_of_pos_right htwoRhoPos).2 hmultiplierSq
  -- Combine the objective lower bound with the completed-square estimate.
  rw [augmentedLagrangian_def]
  have hobjective := h.objectiveLower_le x hx
  linarith

/-- The vector-multiplier augmented Lagrangian equals the continuous-dual augmented
Lagrangian evaluated at the linear functional given by inner product with the multiplier
in the first argument. -/
theorem augmentedLagrangian_eq_dual
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    augmentedLagrangian f c ρ x multiplier =
      _root_.augmentedLagrangian f c (innerSL ℝ multiplier) ρ x := rfl

end LALM

end
