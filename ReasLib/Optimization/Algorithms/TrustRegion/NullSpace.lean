/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ReasLib.Analysis.Matrix.Pseudoinverse
public import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem
public import ReasLib.Optimization.EqualityConstrained.NullSpace
public import ReasLib.Optimization.EqualityConstrained.NullSpaceBasis

/-!
# Null-space trust-region method for equality constraints

The stopping residual adds the constraint residual norm and the norm
of the gradient projected into null-space coordinates. Each active stage
tests the incoming penalty against a threshold computed from the normal
step and the Jacobian pseudoinverse. The trial step must give sufficient
model reduction in terms of both feasibility and the reduced gradient,
using the radius left after the normal step.

The actual-to-predicted reduction ratio governs acceptance of the trial
point and selection of the next trust-region radius.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {ambientDim constraintDim tangentDim : ℕ}

/-- The stopping residual is the sum of the Euclidean norms of the constraint residual
and the reduced gradient `Zᵀ g`. -/
def nullSpaceStoppingResidual
    (c : EuclideanSpace ℝ (Fin constraintDim))
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ) (g : EuclideanSpace ℝ (Fin ambientDim)) : ℝ :=
  ‖c‖ + ‖EqualityConstrained.NullSpace.reducedGradient Z g‖

/-- The stopping residual equals `‖c‖ + ‖Zᵀ g‖`. -/
theorem nullSpaceStoppingResidual_eq
    (c : EuclideanSpace ℝ (Fin constraintDim))
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ) (g : EuclideanSpace ℝ (Fin ambientDim)) :
    nullSpaceStoppingResidual c Z g = ‖c‖ + ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ :=
  rfl

namespace NullSpaceTrustRegionMethod

/-- The reset value for an insufficient incoming penalty is
`‖APlus (g + (1 / 2) B dHat)‖ + 2ρ`. -/
def penaltyUpdate
    (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim)) (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim)) (ρ : ℝ) : ℝ :=
  ‖Matrix.toEuclideanLin APlus
      (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat)‖ + (2 : ℝ) * ρ

/-- The penalty reset is twice `ρ` plus the norm of the pseudoinverse applied to the
gradient corrected by half the Hessian action on `dHat`. -/
theorem penaltyUpdate_eq
    (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim)) (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim)) (ρ : ℝ) :
    penaltyUpdate APlus g B dHat ρ =
      ‖Matrix.toEuclideanLin APlus
          (g + (1 / 2 : ℝ) • Matrix.toEuclideanLin B dHat)‖ + (2 : ℝ) * ρ :=
  rfl

/-- The incoming penalty `σ` is acceptable when it is at least the reset threshold
`‖APlus (g + (1 / 2) B dHat)‖ + 2ρ`. -/
def penaltyAccepts
    (σ : ℝ) (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim)) (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim)) (ρ : ℝ) : Prop :=
  penaltyUpdate APlus g B dHat ρ ≤ σ

/-- The penalty test is equivalent to the weak inequality between the reset threshold
and the incoming penalty. -/
theorem penaltyAccepts_iff
    (σ : ℝ) (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim)) (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim)) (ρ : ℝ) :
    penaltyAccepts σ APlus g B dHat ρ ↔
      penaltyUpdate APlus g B dHat ρ ≤ σ :=
  Iff.rfl

/-- The predicted reduction is the decrease of the local model from zero to the trial step. -/
def modelReduction
    (predictedModel : EuclideanSpace ℝ (Fin ambientDim) → ℝ)
    (d : EuclideanSpace ℝ (Fin ambientDim)) : ℝ :=
  predictedModel 0 - predictedModel d

/-- The model reduction at `d` is the model value at zero minus its value at `d`. -/
theorem modelReduction_eq
    (predictedModel : EuclideanSpace ℝ (Fin ambientDim) → ℝ)
    (d : EuclideanSpace ℝ (Fin ambientDim)) :
    modelReduction predictedModel d =
      predictedModel 0 - predictedModel d :=
  rfl

/-- The normal step `dHat` lies within the trust-region radius, and the predicted reduction
dominates both the constraint and reduced-gradient bounds. The bounds use the Euclidean operator
norms of `APlus` and `B` and the radius remaining after the normal step. -/
def TrialStepCondition
    (predictedReduction ρ₁ ρ₂ : ℝ)
    (c : EuclideanSpace ℝ (Fin constraintDim))
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim))
    (trustRegionRadius : ℝ)
    (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim)) : Prop :=
  ‖dHat‖ ≤ trustRegionRadius ∧
    (if ‖APlus‖ = 0 then
      ρ₁ * ‖c‖
    else
      ρ₁ * min ‖c‖ (trustRegionRadius / ‖APlus‖)) ≤
      predictedReduction ∧
    ρ₂ * min ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ 1 *
        min
          (Real.sqrt (trustRegionRadius ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))
          (‖EqualityConstrained.NullSpace.reducedGradient Z g‖ / (1 + ‖B‖)) ≤
      predictedReduction

/-- The trial-step condition is equivalent to the normal-step radius bound and the two
predicted-reduction bounds, with a separate constraint bound when the pseudoinverse norm is zero. -/
theorem trialStepCondition_iff
    (predictedReduction ρ₁ ρ₂ : ℝ)
    (c : EuclideanSpace ℝ (Fin constraintDim))
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim))
    (trustRegionRadius : ℝ)
    (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim)) :
    TrialStepCondition
        predictedReduction
        ρ₁
        ρ₂
        c
        Z
        g
        trustRegionRadius
        APlus
        B
        dHat ↔
      ‖dHat‖ ≤ trustRegionRadius ∧
        (if ‖APlus‖ = 0 then
          ρ₁ * ‖c‖
        else
          ρ₁ * min ‖c‖ (trustRegionRadius / ‖APlus‖)) ≤
          predictedReduction ∧
        ρ₂ * min ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ 1 *
            min
              (Real.sqrt (trustRegionRadius ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))
              (‖EqualityConstrained.NullSpace.reducedGradient Z g‖ / (1 + ‖B‖)) ≤
          predictedReduction :=
  Iff.rfl

/-- If the predicted reduction of a null-space trust-region step dominates the constraint and
reduced-gradient bounds, it dominates their maximum. The constraint bound separates the case of
zero Euclidean operator norm of `APlus`. The reduced-gradient bound uses the radius remaining
after the normal step and the Euclidean operator norm of `B`. -/
theorem predictedReduction_ge_max
    (predictedReduction ρ₁ ρ₂ : ℝ)
    (c : EuclideanSpace ℝ (Fin constraintDim))
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim))
    (trustRegionRadius : ℝ)
    (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim))
    (h_constraint :
      (if ‖APlus‖ = 0 then
        ρ₁ * ‖c‖
      else
        ρ₁ * min ‖c‖ (trustRegionRadius / ‖APlus‖)) ≤
        predictedReduction)
    (h_gradient :
      ρ₂ * min ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ 1 *
          min
            (Real.sqrt (trustRegionRadius ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))
            (‖EqualityConstrained.NullSpace.reducedGradient Z g‖ / (1 + ‖B‖)) ≤
        predictedReduction) :
    max
        (if ‖APlus‖ = 0 then
          ρ₁ * ‖c‖
        else
          ρ₁ * min ‖c‖ (trustRegionRadius / ‖APlus‖))
        (ρ₂ * min ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ 1 *
          min
            (Real.sqrt (trustRegionRadius ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))
            (‖EqualityConstrained.NullSpace.reducedGradient Z g‖ / (1 + ‖B‖))) ≤
      predictedReduction := by
  exact max_le h_constraint h_gradient

/-- The point update takes the trial step when the reduction ratio `r` strictly exceeds
`β₀` and otherwise keeps `x`. -/
def acceptedPoint (β₀ : ℝ) (x d : EuclideanSpace ℝ (Fin ambientDim)) (r : ℝ) :
    EuclideanSpace ℝ (Fin ambientDim) :=
  if β₀ < r then x + d else x

/-- The point update equals `x + d` for `β₀ < r` and `x` otherwise. -/
theorem acceptedPoint_eq (β₀ : ℝ) (x d : EuclideanSpace ℝ (Fin ambientDim)) (r : ℝ) :
    acceptedPoint β₀ x d r = if β₀ < r then x + d else x :=
  rfl

/-- The next radius lies in `(β₃ * ‖d‖, β₄ * Δ)` if `r < β₂` and in
`(Δ, β₁ * Δ)` otherwise. Both intervals are open. -/
def RadiusUpdateCondition
    (β₁ β₂ β₃ β₄ Δ : ℝ) (d : EuclideanSpace ℝ (Fin ambientDim)) (r ΔNext : ℝ) : Prop :=
  if r < β₂ then
    ΔNext ∈ Set.Ioo (β₃ * ‖d‖) (β₄ * Δ)
  else
    ΔNext ∈ Set.Ioo Δ (β₁ * Δ)

/-- The radius update condition is equivalent to membership in the open interval
selected by the strict comparison of `r` with `β₂`. -/
theorem radiusUpdateCondition_iff
    (β₁ β₂ β₃ β₄ Δ : ℝ) (d : EuclideanSpace ℝ (Fin ambientDim)) (r ΔNext : ℝ) :
    RadiusUpdateCondition β₁ β₂ β₃ β₄ Δ d r ΔNext ↔
      (if r < β₂ then
        ΔNext ∈ Set.Ioo (β₃ * ‖d‖) (β₄ * Δ)
      else
        ΔNext ∈ Set.Ioo Δ (β₁ * Δ)) :=
  Iff.rfl

end NullSpaceTrustRegionMethod

/-- A recorded null-space trust-region run on a fixed equality-constrained problem.
It records initial data at index one, the penalty function and problem maps, and stagewise
iterates, radii, penalties, residuals, gradients, Jacobians, kernel bases, pseudoinverses,
Hessian approximations, normal and trial steps, models, reductions, and ratios. Its laws
identify the problem data at each iterate and govern the penalty, trial-step decrease,
point acceptance, and radius updates at one-based stages where the stopping test fails. -/
structure NullSpaceTrustRegionMethod (n m t : ℕ) where
  β₀ : ℝ
  β₁ : ℝ
  β₂ : ℝ
  β₃ : ℝ
  β₄ : ℝ
  ρ : ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  ε : ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  initialRadius : ℝ
  initialIncomingSigma : ℝ
  penaltyFunction : EuclideanSpace ℝ (Fin n) → ℝ
  constraintResidualAt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  gradientAt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  constraintJacobianAt : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ
  predictedModel : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  radius : ℕ → ℝ
  incomingSigma : ℕ → ℝ
  stageSigma : ℕ → ℝ
  constraintResidual : ℕ → EuclideanSpace ℝ (Fin m)
  constraintJacobian : ℕ → Matrix (Fin n) (Fin m) ℝ
  nullSpaceBasis : ℕ → Matrix (Fin n) (Fin t) ℝ
  gradient : ℕ → EuclideanSpace ℝ (Fin n)
  hessianApproximation : ℕ → Matrix (Fin n) (Fin n) ℝ
  dHat : ℕ → EuclideanSpace ℝ (Fin n)
  aPseudoInverse : ℕ → Matrix (Fin m) (Fin n) ℝ
  trialStep : ℕ → EuclideanSpace ℝ (Fin n)
  actualReduction : ℕ → ℝ
  predictedReduction : ℕ → ℝ
  ratio : ℕ → ℝ
  beta3_pos : 0 < β₃
  beta3_lt_beta4 : β₃ < β₄
  beta4_lt_one : β₄ < 1
  one_lt_beta1 : 1 < β₁
  beta0_nonneg : 0 ≤ β₀
  beta0_le_beta2 : β₀ ≤ β₂
  beta2_lt_one : β₂ < 1
  beta2_pos : 0 < β₂
  rho1_nonneg : 0 ≤ ρ₁
  rho2_nonneg : 0 ≤ ρ₂
  epsilon_nonneg : 0 ≤ ε
  initialRadius_pos : 0 < initialRadius
  initialIncomingSigma_pos : 0 < initialIncomingSigma
  iterate_one : iterate 1 = initialPoint
  radius_one : radius 1 = initialRadius
  incomingSigma_one : incomingSigma 1 = initialIncomingSigma
  radius_pos : ∀ k : ℕ, 1 ≤ k → 0 < radius k
  constraintResidual_spec :
    ∀ k : ℕ, 1 ≤ k →
      constraintResidual k = constraintResidualAt (iterate k)
  gradient_spec :
    ∀ k : ℕ, 1 ≤ k →
      gradient k = gradientAt (iterate k)
  constraintJacobian_spec :
    ∀ k : ℕ, 1 ≤ k →
      constraintJacobian k = constraintJacobianAt (iterate k)
  nullSpaceBasis_spec :
    ∀ k : ℕ, 1 ≤ k →
      EqualityConstrained.NullSpace.IsBasisFor (constraintJacobian k) (nullSpaceBasis k)
  aPseudoInverse_spec :
    ∀ k : ℕ, 1 ≤ k →
      aPseudoInverse k = Matrix.pseudoinverse (constraintJacobian k)
  stageSigma_eq_incoming_of_stepTwoAccepts :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
      NullSpaceTrustRegionMethod.penaltyAccepts
          (incomingSigma k)
          (aPseudoInverse k)
          (gradient k)
          (hessianApproximation k)
          (dHat k)
          ρ →
        stageSigma k = incomingSigma k
  stageSigma_eq_reset_of_not_stepTwoAccepts :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
      ¬ NullSpaceTrustRegionMethod.penaltyAccepts
            (incomingSigma k)
            (aPseudoInverse k)
            (gradient k)
            (hessianApproximation k)
            (dHat k)
            ρ →
        stageSigma k =
          NullSpaceTrustRegionMethod.penaltyUpdate
            (aPseudoInverse k)
            (gradient k)
            (hessianApproximation k)
            (dHat k)
            ρ
  trialStepCondition_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        NullSpaceTrustRegionMethod.TrialStepCondition
          (NullSpaceTrustRegionMethod.modelReduction
            (predictedModel k)
            (trialStep k))
          ρ₁
          ρ₂
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k)
          (radius k)
          (aPseudoInverse k)
          (hessianApproximation k)
          (dHat k)
  actualReduction_spec_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        actualReduction k =
          TrustRegionSubproblem.actualReduction
            (iterate k)
            penaltyFunction
            (trialStep k)
  predictedReduction_spec_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        predictedReduction k =
          NullSpaceTrustRegionMethod.modelReduction
            (predictedModel k)
            (trialStep k)
  ratio_eq_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        ratio k = actualReduction k / predictedReduction k
  iterate_succ_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        iterate (k + 1) =
          NullSpaceTrustRegionMethod.acceptedPoint
            β₀
            (iterate k)
            (trialStep k)
            (ratio k)
  radius_succ_spec_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        NullSpaceTrustRegionMethod.RadiusUpdateCondition
            β₁
            β₂
            β₃
            β₄
            (radius k)
            (trialStep k)
            (ratio k)
            (radius (k + 1))
  incomingSigma_succ_of_not_terminated :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (nullSpaceStoppingResidual
          (constraintResidual k)
          (nullSpaceBasis k)
          (gradient k) ≤ ε) →
        incomingSigma (k + 1) = stageSigma k

namespace NullSpaceTrustRegionMethod

/-- The iterate sequence recorded by a null-space trust-region run. -/
def iterates
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) :
    ℕ → EuclideanSpace ℝ (Fin ambientDim) :=
  method.iterate

/-- Evaluating the iterate sequence at stage `k` gives the recorded iterate. -/
theorem iterates_apply
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    method.iterates k = method.iterate k :=
  rfl

/-- The reduced gradient at stage `k` is `Z_kᵀ g_k` for the recorded basis and gradient. -/
def reducedGradientAt
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin tangentDim) :=
  EqualityConstrained.NullSpace.reducedGradient (method.nullSpaceBasis k) (method.gradient k)

/-- The stopping test at stage `k` is `‖c_k‖ + ‖Z_kᵀ g_k‖ ≤ ε`. -/
def terminatedAt
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    Prop :=
  nullSpaceStoppingResidual
      (method.constraintResidual k)
      (method.nullSpaceBasis k)
      (method.gradient k) ≤
    method.ε

/-- Termination at stage `k` is equivalent to the stopping residual being at most `ε`. -/
theorem terminatedAt_iff
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    method.terminatedAt k ↔
      nullSpaceStoppingResidual
          (method.constraintResidual k)
          (method.nullSpaceBasis k)
          (method.gradient k) ≤
        method.ε :=
  Iff.rfl

/-- The incoming penalty at stage `k` passes the penalty test for the recorded stage data. -/
def penaltyAcceptsAt
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    Prop :=
  penaltyAccepts
    (method.incomingSigma k)
    (method.aPseudoInverse k)
    (method.gradient k)
    (method.hessianApproximation k)
    (method.dHat k)
    method.ρ

/-- Acceptance of the incoming penalty is equivalent to the penalty test applied to
the stored pseudoinverse, gradient, Hessian approximation, and normal step. -/
theorem penaltyAcceptsAt_iff
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    method.penaltyAcceptsAt k ↔
      penaltyAccepts
        (method.incomingSigma k)
        (method.aPseudoInverse k)
        (method.gradient k)
        (method.hessianApproximation k)
        (method.dHat k)
        method.ρ :=
  Iff.rfl

/-- The point update at stage `k` uses the recorded iterate, trial step, and reduction ratio. -/
def acceptedPointAt
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin ambientDim) :=
  acceptedPoint
    method.β₀
    (method.iterate k)
    (method.trialStep k)
    (method.ratio k)

/-- The stagewise point update equals the standalone update on the recorded stage data. -/
theorem acceptedPointAt_eq
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    method.acceptedPointAt k =
      acceptedPoint
        method.β₀
        (method.iterate k)
        (method.trialStep k)
        (method.ratio k) :=
  rfl

/-- The stored successor radius satisfies the open-interval rule for the recorded trial
step, radius, and reduction ratio. -/
def nextRadiusConditionAt
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    Prop :=
  RadiusUpdateCondition
    method.β₁
    method.β₂
    method.β₃
    method.β₄
    (method.radius k)
    (method.trialStep k)
    (method.ratio k)
    (method.radius (k + 1))

/-- The stagewise radius condition is equivalent to applying the radius update rule to
the recorded stage data and successor radius. -/
theorem nextRadiusConditionAt_iff
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim) (k : ℕ) :
    method.nextRadiusConditionAt k ↔
      RadiusUpdateCondition
        method.β₁
        method.β₂
        method.β₃
        method.β₄
        (method.radius k)
        (method.trialStep k)
        (method.ratio k)
        (method.radius (k + 1)) :=
  Iff.rfl

/-- At a nonterminal stage `k ≥ 1`, the predicted reduction of the recorded trial step
satisfies the trial-step condition for that stage. -/
theorem trialStepCondition_at
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (h_not_term : ¬ method.terminatedAt k) :
    TrialStepCondition
      (modelReduction
        (method.predictedModel k)
        (method.trialStep k))
      method.ρ₁
      method.ρ₂
      (method.constraintResidual k)
      (method.nullSpaceBasis k)
      (method.gradient k)
      (method.radius k)
      (method.aPseudoInverse k)
      (method.hessianApproximation k)
      (method.dHat k) :=
  method.trialStepCondition_of_not_terminated k hk h_not_term

/-- At a nonterminal stage `k ≥ 1`, the recorded actual reduction is the penalty
function decrease from the iterate to the trial point. -/
theorem actualReduction_spec_at
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (h_not_term : ¬ method.terminatedAt k) :
    method.actualReduction k =
      TrustRegionSubproblem.actualReduction
        (method.iterate k)
        method.penaltyFunction
        (method.trialStep k) :=
  method.actualReduction_spec_of_not_terminated k hk h_not_term

/-- At a nonterminal stage `k ≥ 1`, the recorded predicted reduction is the decrease
of the stage model from zero to the recorded trial step. -/
theorem predictedReduction_spec_at
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (h_not_term : ¬ method.terminatedAt k) :
    method.predictedReduction k =
      modelReduction
        (method.predictedModel k)
        (method.trialStep k) :=
  method.predictedReduction_spec_of_not_terminated k hk h_not_term

/-- At a nonterminal stage `k ≥ 1`, the recorded ratio is the actual reduction
divided by the predicted reduction. -/
theorem ratio_eq_at
    (method : NullSpaceTrustRegionMethod ambientDim constraintDim tangentDim)
    {k : ℕ} (hk : 1 ≤ k) (h_not_term : ¬ method.terminatedAt k) :
    method.ratio k = method.actualReduction k / method.predictedReduction k :=
  method.ratio_eq_of_not_terminated k hk h_not_term

end NullSpaceTrustRegionMethod
