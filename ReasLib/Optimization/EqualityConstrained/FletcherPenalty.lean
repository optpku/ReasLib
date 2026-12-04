/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.LinearAlgebra.Matrix.Pseudoinverse

/-!
# Fletcher's penalty for equality constraints

The multiplier estimate applies a chosen Moore–Penrose inverse of the
matrix of constraint gradients to the objective gradient. The penalty
subtracts the pairing of the multiplier estimate with the constraint
residual and adds half the weighted sum of squared residuals. A common
weight gives the scalar version using the squared Euclidean norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), as credited at the ReasBook project level.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.FletcherPenalty
variable {n m : ℕ}

/-- the equality-constraint Jacobian matrix whose
`i`th column is `∇ c_i(x)`. -/
def constraintJacobian
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  fun j i ↦ gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ c y i) x j

/-- evaluating `constraintJacobian c x` recovers
the matrix whose columns are the equality-constraint gradients at `x`. -/
theorem constraintJacobian_apply
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    constraintJacobian c x =
      fun j i ↦ gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ c y i) x j := by
  -- The Jacobian owner is defined by this coordinate formula.
  rfl

/-- `Aplus` gives a Moore–Penrose inverse of the equality-constraint Jacobian at each point. -/
abbrev IsJacobianPseudoinverseField
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), Matrix.IsMoorePenroseInverse (constraintJacobian c x) (Aplus x)

/-- The Jacobian pseudoinverse field condition is the pointwise Moore–Penrose relation. -/
theorem IsJacobianPseudoinverseField_iff
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) :
    IsJacobianPseudoinverseField c Aplus ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        Matrix.IsMoorePenroseInverse (constraintJacobian c x) (Aplus x) := by
  -- This is exactly the abbreviation defining the chosen pseudoinverse field.
  rfl

/-- Fletcher’s multiplier estimate applies `Aplus x` to `gradient f x`. -/
def multiplierEstimate
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin (Aplus x) (gradient f x)

/-- The multiplier estimate at `x` is the action of `Aplus x` on the objective gradient. -/
theorem multiplierEstimate_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    multiplierEstimate f Aplus x =
      Matrix.toEuclideanLin (Aplus x) (gradient f x) := by
  -- The multiplier estimate owner is defined by the matrix action on `gradient f x`.
  rfl

/-- the generic equality-constrained smooth exact
penalty formula attached to a multiplier map and diagonal penalty vector. -/
def diagonalPenalty
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (multiplierEstimate c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - dotProduct (multiplierEstimate x) (c x) +
    (1 / 2 : ℝ) * ∑ i : Fin m, σ i * (c x i) ^ (2 : ℕ)

/-- The diagonal penalty evaluates to the objective minus the multiplier pairing plus
one half of the weighted sum of squared constraint values. -/
theorem diagonalPenalty_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (multiplierEstimate c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    diagonalPenalty f multiplierEstimate c σ x =
      f x - dotProduct (multiplierEstimate x) (c x) +
        (1 / 2 : ℝ) * ∑ i : Fin m, σ i * (c x i) ^ (2 : ℕ) := by
  -- The generic penalty owner is defined by this explicit expression.
  rfl

/-- the constant diagonal penalty vector with every
entry equal to the same scalar `σ`. -/
def constantWeights (σ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun _ : Fin m ↦ σ)

/-- `constantWeights σ` unfolds to the
constant penalty vector with value `σ` in every component. -/
theorem constantWeights_def (σ : ℝ) :
    constantWeights σ = WithLp.toLp 2 (fun _ : Fin m ↦ σ) := by
  -- The constant penalty vector owner is defined by this constant function.
  rfl

/-- the simple equal-parameter smooth exact penalty
obtained by taking all diagonal entries equal to the same scalar `σ`. -/
def scalarPenalty
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (multiplierEstimate c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - dotProduct (multiplierEstimate x) (c x) + ((1 / 2 : ℝ) * σ) * ‖c x‖ ^ (2 : ℕ)

/-- The scalar penalty evaluates to the objective minus the multiplier pairing plus
`σ / 2` times the squared norm of the constraint values. -/
theorem scalarPenalty_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (multiplierEstimate c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    scalarPenalty f multiplierEstimate c σ x =
      f x - dotProduct (multiplierEstimate x) (c x) +
        ((1 / 2 : ℝ) * σ) * ‖c x‖ ^ (2 : ℕ) := by
  -- The simple penalty owner is defined by this explicit formula.
  rfl

/-- Specializing `diagonalPenalty` to zero diagonal penalty gives the
formula `P(x) = f x - π(x)ᵀ c(x)` for an arbitrary selector `π`. -/
theorem diagonalPenalty_zeroWeights_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    diagonalPenalty f π c (constantWeights 0) x =
      f x - dotProduct (π x) (c x) := by
  simp [diagonalPenalty, constantWeights_def]

end ReasLib.Optimization.FletcherPenalty
