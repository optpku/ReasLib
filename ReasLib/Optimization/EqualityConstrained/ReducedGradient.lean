/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reduced gradients by elimination of basic variables

A map from nonbasic to basic variables defines the reduced objective and
constraints. The chain rule expresses the reduced objective gradient using
the two partial gradients and the Jacobian of the basic-variable map. When
the reduced constraints vanish on a neighborhood and the basic constraint
Jacobian is invertible, the multiplier obtained from basic stationarity
makes the nonbasic Lagrangian gradient equal to the reduced gradient.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 11.2.
-/

public section

noncomputable section

namespace EqualityConstrained

variable {nB nN : ℕ}

/-- The `x_B`-partial gradient of `f`. -/
abbrev _root_.partialGradientB
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : EuclideanSpace ℝ (Fin nB) :=
  gradient (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN) xB

/-- The basic partial gradient is the gradient of the slice with the nonbasic variable fixed. -/
theorem partialGradientB_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    partialGradientB f xB xN = gradient (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN) xB :=
  rfl

/-- The `x_N`-partial gradient of `f`. -/
abbrev _root_.partialGradientN
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : EuclideanSpace ℝ (Fin nN) :=
  gradient (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN) xN

/-- The nonbasic partial gradient is the gradient of the slice with the basic variable fixed. -/
theorem partialGradientN_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    partialGradientN f xB xN = gradient (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN) xN :=
  rfl

/-- The Jacobian matrix of the basic-variable map `xBMap : x_N ↦ x_B(x_N)`. -/
abbrev basicVariableJacobian
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : Matrix (Fin nB) (Fin nN) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
    (fderiv ℝ xBMap xN).toLinearMap

/-- The basic-variable Jacobian is the derivative matrix in the input and output Euclidean bases. -/
theorem basicVariableJacobian_eq
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN)) :
    basicVariableJacobian xBMap xN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (fderiv ℝ xBMap xN).toLinearMap :=
  rfl

/-- The `x_B`-Jacobian matrix of the constraint map `c`. -/
abbrev _root_.constraintJacobianB
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    Matrix (Fin nB) (Fin nB) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
    (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB).toLinearMap

/-- The basic constraint Jacobian represents the slice derivative with the nonbasic variable fixed. -/
theorem constraintJacobianB_eq
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    constraintJacobianB c xB xN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB).toLinearMap :=
  rfl

/-- The `x_N`-Jacobian matrix of the constraint map `c`. -/
abbrev _root_.constraintJacobianN
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    Matrix (Fin nB) (Fin nN) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
    (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN).toLinearMap

/-- The nonbasic constraint Jacobian represents the slice derivative with the basic variable fixed. -/
theorem constraintJacobianN_eq
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    constraintJacobianN c xB xN =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
        (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN).toLinearMap :=
  rfl

/-- The reduced objective `x_N ↦ f (x_B(x_N), x_N)`. -/
@[expose] def reducedObjective
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : ℝ :=
  f (xBMap xN) xN

/-- The reduced objective evaluates the objective along the supplied elimination graph. -/
theorem reducedObjective_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    reducedObjective f xBMap xN = f (xBMap xN) xN :=
  rfl

/-- The reduced constraint map `x_N ↦ c (x_B(x_N), x_N)`. -/
@[expose] def reducedConstraint
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : EuclideanSpace ℝ (Fin nB) :=
  c (xBMap xN) xN

/-- The reduced constraint evaluates the constraint along the supplied elimination graph. -/
theorem reducedConstraint_eq
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    reducedConstraint c xBMap xN = c (xBMap xN) xN :=
  rfl

/-- The reduced-space Lagrangian
`x_N ↦ reducedObjective f xBMap x_N - ⟪λ, reducedConstraint c xBMap x_N⟫`. -/
@[expose] def reducedLagrangian
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : ℝ :=
  reducedObjective f xBMap xN - inner ℝ lam (reducedConstraint c xBMap xN)

/-- The reduced Lagrangian subtracts the fixed multiplier pairing from the reduced objective. -/
theorem reducedLagrangian_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    reducedLagrangian f c lam xBMap xN =
      reducedObjective f xBMap xN - inner ℝ lam (reducedConstraint c xBMap xN) :=
  rfl

/-- The reduced gradient at `x_N` is the gradient of the
reduced objective `x_N ↦ f (x_B(x_N), x_N)`, where `xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)` is the basic-variable
map determined by the elimination equations. -/
@[expose] def reducedGradient
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : EuclideanSpace ℝ (Fin nN) :=
  gradient (reducedObjective f xBMap) xN

/-- The reduced gradient is the gradient of the objective restricted to the elimination graph. -/
theorem reducedGradient_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) :
    reducedGradient f xBMap xN = gradient (reducedObjective f xBMap) xN :=
  rfl

/-- The reduced multiplier applies the inverse transpose of the basic constraint Jacobian to the basic
partial gradient of the objective, using the total matrix inverse. -/
@[expose] def reducedMultiplier
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN)) : EuclideanSpace ℝ (Fin nB) :=
  Matrix.toEuclideanLin
    ((((constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) : Matrix (Fin nB) (Fin nB) ℝ)
    (partialGradientB f (xBMap xN) xN)

/-- The reduced multiplier is given pointwise by the inverse transpose of the basic constraint block
applied to the basic partial gradient of the objective. -/
theorem reducedMultiplier_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN)) :
    reducedMultiplier f c xBMap xN =
      Matrix.toEuclideanLin
        ((((constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) :
          Matrix (Fin nB) (Fin nB) ℝ)
        (partialGradientB f (xBMap xN) xN) :=
  rfl

/-- Pairing against `Aᵀ g_B` is the same as
pairing `g_B` against `A v`. -/
private lemma inner_toEuclideanLin_transpose_apply
    (A : Matrix (Fin nB) (Fin nN) ℝ) (gB : EuclideanSpace ℝ (Fin nB)) (v : EuclideanSpace ℝ (Fin nN)) :
    inner ℝ (Matrix.toEuclideanLin A.transpose gB) v =
      inner ℝ gB (Matrix.toEuclideanLin A v) := by
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A.transpose) = Matrix.toEuclideanLin A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A.transpose)).symm
  -- Rewrite the transpose action through the adjoint of `Matrix.toEuclideanLin A.transpose`.
  calc
    inner ℝ (Matrix.toEuclideanLin A.transpose gB) v
        = inner ℝ gB ((Matrix.toEuclideanLin A.transpose).adjoint v) := by
            symm
            simpa using
              (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A.transpose) gB v)
    _ = inner ℝ gB (Matrix.toEuclideanLin A v) := by
          rw [hadj]

/-- The matrix `basicVariableJacobian`
acts by the derivative of the basic-variable map. -/
lemma basicVariableJacobian_apply
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (v : EuclideanSpace ℝ (Fin nN)) :
    Matrix.toEuclideanLin (basicVariableJacobian xBMap xN) v =
      fderiv ℝ xBMap xN v := by
  have hToLin :
      Matrix.toLin
          (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
          (basicVariableJacobian xBMap xN) v =
        (fderiv ℝ xBMap xN).toLinearMap v := by
    -- Reconstruct the derivative map from its matrix on the Euclidean bases.
    rw [basicVariableJacobian_eq]
    exact
      congrArg
        (fun L : EuclideanSpace ℝ (Fin nN) →ₗ[ℝ] EuclideanSpace ℝ (Fin nB) => L v)
        (Matrix.toLin_toMatrix
          (v₁ := (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis)
          (v₂ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
          ((fderiv ℝ xBMap xN).toLinearMap))
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact hToLin

/-- The basic constraint Jacobian matrix acts by
the derivative of the `x_B`-slice of the constraint map. -/
lemma constraintJacobianB_apply
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (v : EuclideanSpace ℝ (Fin nB)) :
    Matrix.toEuclideanLin (constraintJacobianB c xB xN) v =
      fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB v := by
  have hToLin :
      Matrix.toLin
          (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
          (constraintJacobianB c xB xN) v =
        (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB).toLinearMap v := by
    -- Reconstruct the basic slice derivative from its Jacobian matrix.
    rw [constraintJacobianB_eq]
    exact
      congrArg
        (fun L : EuclideanSpace ℝ (Fin nB) →ₗ[ℝ] EuclideanSpace ℝ (Fin nB) => L v)
        (Matrix.toLin_toMatrix
          (v₁ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
          (v₂ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
          ((fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB).toLinearMap))
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact hToLin

/-- The nonbasic constraint Jacobian matrix acts by
the derivative of the `x_N`-slice of the constraint map. -/
lemma constraintJacobianN_apply
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (v : EuclideanSpace ℝ (Fin nN)) :
    Matrix.toEuclideanLin (constraintJacobianN c xB xN) v =
      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN v := by
  have hToLin :
      Matrix.toLin
          (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
          (constraintJacobianN c xB xN) v =
        (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN).toLinearMap v := by
    -- Reconstruct the nonbasic slice derivative from its Jacobian matrix.
    rw [constraintJacobianN_eq]
    exact
      congrArg
        (fun L : EuclideanSpace ℝ (Fin nN) →ₗ[ℝ] EuclideanSpace ℝ (Fin nB) => L v)
        (Matrix.toLin_toMatrix
          (v₁ := (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis)
          (v₂ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
          ((fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN).toLinearMap))
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact hToLin

/-- Composing `Function.uncurry g` with the
basic-variable slice recovers `fun yB ↦ g yB xN`. -/
private lemma uncurryCompBasicSlice_eq
    {α : Type*} (g : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → α) (xN : EuclideanSpace ℝ (Fin nN)) :
    (Function.uncurry g) ∘ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ (yB, xN)) = fun yB ↦ g yB xN := by
  funext yB
  rfl

/-- Composing `Function.uncurry g` with the
nonbasic-variable slice recovers `fun yN ↦ g xB yN`. -/
private lemma uncurryCompNonbasicSlice_eq
    {α : Type*} (g : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → α) (xB : EuclideanSpace ℝ (Fin nB)) :
    (Function.uncurry g) ∘ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ (xB, yN)) = fun yN ↦ g xB yN := by
  funext yN
  rfl

/-- Composing `Function.uncurry g` with the
elimination graph `yN ↦ (xBMap yN, yN)` recovers `fun yN ↦ g (xBMap yN) yN`. -/
private lemma uncurryCompGraph_eq
    {α : Type*} (g : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → α) (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) :
    (Function.uncurry g) ∘ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ (xBMap yN, yN)) =
      fun yN ↦ g (xBMap yN) yN := by
  funext yN
  rfl

/-- The derivative of `Function.uncurry f`
along a split direction `(u, v)` is the sum of the two partial-gradient pairings. -/
private lemma uncurryFDeriv_apply_eq_inner_partialGradients
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (u : EuclideanSpace ℝ (Fin nB))
    (v : EuclideanSpace ℝ (Fin nN))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xB, xN)) :
    fderiv ℝ (Function.uncurry f) (xB, xN) (u, v) =
      inner ℝ (partialGradientB f xB xN) u +
        inner ℝ (partialGradientN f xB xN) v := by
  have hBasicSlice :
      HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN)
        ((fderiv ℝ (Function.uncurry f) (xB, xN)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xB := by
    have hInl :
        HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ (yB, xN))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))
          xB := by
      simpa using (hasFDerivAt_prodMk_left (e₀ := xB) (f₀ := xN))
    -- Normalize the left slice before reading off the derivative on `(u, 0)`.
    simpa [uncurryCompBasicSlice_eq] using
      (hf.hasFDerivAt.comp xB hInl)
  have hNonbasicSlice :
      HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN)
        ((fderiv ℝ (Function.uncurry f) (xB, xN)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xN := by
    -- Normalize the right slice before reading off the derivative on `(0, v)`.
    simpa [uncurryCompNonbasicSlice_eq] using
      (hf.hasFDerivAt.comp xN (hasFDerivAt_prodMk_right (e₀ := xB) (f₀ := xN)))
  have hBasicGrad :
      HasGradientAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN) (partialGradientB f xB xN) xB := by
    -- The basic slice gradient is exactly `partialGradientB`.
    simpa [partialGradientB_eq] using hBasicSlice.differentiableAt.hasGradientAt
  have hNonbasicGrad :
      HasGradientAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN) (partialGradientN f xB xN) xN := by
    -- The nonbasic slice gradient is exactly `partialGradientN`.
    simpa [partialGradientN_eq] using hNonbasicSlice.differentiableAt.hasGradientAt
  have hBasicEval :
      fderiv ℝ (Function.uncurry f) (xB, xN) (u, 0) =
        inner ℝ (partialGradientB f xB xN) u := by
    -- Evaluating the derivative on `(u, 0)` reduces to the basic slice derivative.
    calc
      fderiv ℝ (Function.uncurry f) (xB, xN) (u, 0)
          = (((fderiv ℝ (Function.uncurry f) (xB, xN)).comp
                (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))) u) := by
              simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      _ = fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN) xB u := by
            rw [← hBasicSlice.fderiv]
      _ = inner ℝ (partialGradientB f xB xN) u := by
            rw [hBasicGrad.hasFDerivAt.fderiv]
            simp
  have hNonbasicEval :
      fderiv ℝ (Function.uncurry f) (xB, xN) (0, v) =
        inner ℝ (partialGradientN f xB xN) v := by
    -- Evaluating the derivative on `(0, v)` reduces to the nonbasic slice derivative.
    calc
      fderiv ℝ (Function.uncurry f) (xB, xN) (0, v)
          = (((fderiv ℝ (Function.uncurry f) (xB, xN)).comp
                (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))) v) := by
              simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      _ = fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN) xN v := by
            rw [← hNonbasicSlice.fderiv]
      _ = inner ℝ (partialGradientN f xB xN) v := by
            rw [hNonbasicGrad.hasFDerivAt.fderiv]
            simp
  -- Split the product direction into the basic and nonbasic axes.
  calc
    fderiv ℝ (Function.uncurry f) (xB, xN) (u, v)
        = fderiv ℝ (Function.uncurry f) (xB, xN) ((u, 0) + (0, v)) := by
            congr 1
            ext <;> simp
    _ = fderiv ℝ (Function.uncurry f) (xB, xN) (u, 0) +
          fderiv ℝ (Function.uncurry f) (xB, xN) (0, v) := by
            rw [map_add]
    _ = inner ℝ (partialGradientB f xB xN) u +
          inner ℝ (partialGradientN f xB xN) v := by
            rw [hBasicEval, hNonbasicEval]

/-- The derivative of `Function.uncurry c`
along a split direction `(u, v)` is the sum of the basic and nonbasic slice derivatives. -/
private lemma uncurryConstraintFDeriv_apply_eq_sum
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xB : EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (u : EuclideanSpace ℝ (Fin nB))
    (v : EuclideanSpace ℝ (Fin nN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xB, xN)) :
    fderiv ℝ (Function.uncurry c) (xB, xN) (u, v) =
      fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB u +
        fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN v := by
  have hBasicSlice :
      HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN)
        ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xB := by
    have hInl :
        HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ (yB, xN))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))
          xB := by
      simpa using (hasFDerivAt_prodMk_left (e₀ := xB) (f₀ := xN))
    -- Normalize the basic slice before evaluating the product derivative on `(u, 0)`.
    simpa [uncurryCompBasicSlice_eq] using
      (hc.hasFDerivAt.comp xB hInl)
  have hNonbasicSlice :
      HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN)
        ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xN := by
    -- Normalize the nonbasic slice before evaluating the product derivative on `(0, v)`.
    simpa [uncurryCompNonbasicSlice_eq] using
      (hc.hasFDerivAt.comp xN (hasFDerivAt_prodMk_right (e₀ := xB) (f₀ := xN)))
  have hBasicEval :
      fderiv ℝ (Function.uncurry c) (xB, xN) (u, 0) =
        fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB u := by
    -- The left product direction is the basic slice derivative.
    calc
      fderiv ℝ (Function.uncurry c) (xB, xN) (u, 0)
          = (((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
                (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))) u) := by
              simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      _ = fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB u := by
            rw [← hBasicSlice.fderiv]
  have hNonbasicEval :
      fderiv ℝ (Function.uncurry c) (xB, xN) (0, v) =
        fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN v := by
    -- The right product direction is the nonbasic slice derivative.
    calc
      fderiv ℝ (Function.uncurry c) (xB, xN) (0, v)
          = (((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
                (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))) v) := by
              simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      _ = fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN v := by
            rw [← hNonbasicSlice.fderiv]
  -- Split the product direction into the two coordinate axes.
  calc
    fderiv ℝ (Function.uncurry c) (xB, xN) (u, v)
        = fderiv ℝ (Function.uncurry c) (xB, xN) ((u, 0) + (0, v)) := by
            congr 1
            ext <;> simp
    _ = fderiv ℝ (Function.uncurry c) (xB, xN) (u, 0) +
          fderiv ℝ (Function.uncurry c) (xB, xN) (0, v) := by
            rw [map_add]
    _ = fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB u +
          fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN v := by
            rw [hBasicEval, hNonbasicEval]

/-- For a differentiable objective and constraint, the `x_B` partial gradient of the full-space
Lagrangian is the objective basic partial gradient minus the transposed basic constraint block. -/
lemma lagrangianPartialGradientB_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB)) (xB : EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xB, xN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xB, xN)) :
    partialGradientB
        (fun yB yN ↦ f yB yN - inner ℝ lam (c yB yN))
        xB
        xN =
      partialGradientB f xB xN -
        Matrix.toEuclideanLin
          (((constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
          lam := by
  have hObjectiveSlice :
      HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN)
        ((fderiv ℝ (Function.uncurry f) (xB, xN)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xB := by
    have hInl :
        HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ (yB, xN))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))
          xB := by
      simpa using (hasFDerivAt_prodMk_left (e₀ := xB) (f₀ := xN))
    -- Normalize the objective basic slice before taking its gradient.
    simpa [uncurryCompBasicSlice_eq] using
      (hf.hasFDerivAt.comp xB hInl)
  have hObjectiveGrad :
      HasGradientAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN) (partialGradientB f xB xN) xB := by
    -- The objective slice gradient is `partialGradientB`.
    simpa [partialGradientB_eq] using hObjectiveSlice.differentiableAt.hasGradientAt
  have hConstraintSlice :
      HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN)
        ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xB := by
    have hInl :
        HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ (yB, xN))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))
          xB := by
      simpa using (hasFDerivAt_prodMk_left (e₀ := xB) (f₀ := xN))
    -- Normalize the constraint basic slice before differentiating the pairing term.
    simpa [uncurryCompBasicSlice_eq] using
      (hc.hasFDerivAt.comp xB hInl)
  have hPairFunction :
      (fun z : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam z) =
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam) : EuclideanSpace ℝ (Fin nB) → ℝ) := by
    funext z
    simp [InnerProductSpace.toDual_apply_apply]
  have hPair :
      HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam (c yB xN))
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
          (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB))
        xB := by
    -- Compose the basic slice of `c` with the fixed linear functional `z ↦ ⟪λ, z⟫`.
    have hLinear :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam z)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam)
          (c xB xN) := by
      rw [hPairFunction]
      exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam) : EuclideanSpace ℝ (Fin nB) →L[ℝ] ℝ).hasFDerivAt
    have hSliceDeriv :
        fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB =
          (fderiv ℝ (Function.uncurry c) (xB, xN)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))) :=
      hConstraintSlice.fderiv
    have hPairRaw :
        HasFDerivAt (fun yB : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam (c yB xN))
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
            ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))))
          xB := by
      change HasFDerivAt
        (((fun z : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam z) ∘ fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN))
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
          ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))))
        xB
      exact hLinear.comp xB hConstraintSlice
    simpa [hSliceDeriv, ContinuousLinearMap.comp_assoc] using hPairRaw
  have hPairGrad :
      HasGradientAt
        (fun yB : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam (c yB xN))
        (Matrix.toEuclideanLin
          (((constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
          lam)
        xB := by
    -- Identify the derivative of the pairing term with the transpose basic Jacobian block.
    have hDerivative :
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
          (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB)) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))
            (Matrix.toEuclideanLin
              (((constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
              lam) := by
      ext u
      calc
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
            (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB)) u)
            = inner ℝ (fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) xB u) lam := by
                simp [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
                  real_inner_comm]
        _ = inner ℝ (Matrix.toEuclideanLin (constraintJacobianB c xB xN) u) lam := by
              rw [constraintJacobianB_apply]
        _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))
              (Matrix.toEuclideanLin
                (((constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
                lam)) u := by
              simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
                (inner_toEuclideanLin_transpose_apply
                  (constraintJacobianB c xB xN) lam u).symm
    rw [hDerivative] at hPair
    simpa using hPair.hasGradientAt
  have hLagrangianGrad :
      HasGradientAt
        (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN - inner ℝ lam (c yB xN))
        (partialGradientB f xB xN -
          Matrix.toEuclideanLin
            (((constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
            lam)
        xB := by
    have hSub :
        HasFDerivAt
          (fun yB : EuclideanSpace ℝ (Fin nB) ↦ f yB xN - inner ℝ lam (c yB xN))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB)) (partialGradientB f xB xN) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))
              (Matrix.toEuclideanLin
                (((constraintJacobianB c xB xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
                lam))
          xB := by
      -- Differentiate the basic Lagrangian slice as a difference of the objective and pairing.
      exact hObjectiveGrad.hasFDerivAt.sub hPairGrad.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact hSub
  -- Convert the gradient identity back to `partialGradientB`.
  simpa [partialGradientB_eq] using hLagrangianGrad.gradient

/-- For a differentiable objective and constraint, the `x_N` partial gradient of the full-space
Lagrangian is the objective nonbasic partial gradient minus the transposed nonbasic constraint
block. -/
lemma lagrangianPartialGradientN_eq
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (lam : EuclideanSpace ℝ (Fin nB)) (xB : EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xB, xN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xB, xN)) :
    partialGradientN
        (fun yB yN ↦ f yB yN - inner ℝ lam (c yB yN))
        xB
        xN =
      partialGradientN f xB xN -
        Matrix.toEuclideanLin
          (((constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
          lam := by
  have hObjectiveSlice :
      HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN)
        ((fderiv ℝ (Function.uncurry f) (xB, xN)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xN := by
    -- Normalize the objective nonbasic slice before taking its gradient.
    simpa [uncurryCompNonbasicSlice_eq] using
      (hf.hasFDerivAt.comp xN (hasFDerivAt_prodMk_right (e₀ := xB) (f₀ := xN)))
  have hObjectiveGrad :
      HasGradientAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN) (partialGradientN f xB xN) xN := by
    -- The objective slice gradient is `partialGradientN`.
    simpa [partialGradientN_eq] using hObjectiveSlice.differentiableAt.hasGradientAt
  have hConstraintSlice :
      HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN)
        ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))))
        xN := by
    -- Normalize the constraint nonbasic slice before differentiating the pairing term.
    simpa [uncurryCompNonbasicSlice_eq] using
      (hc.hasFDerivAt.comp xN (hasFDerivAt_prodMk_right (e₀ := xB) (f₀ := xN)))
  have hPairFunction :
      (fun z : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam z) =
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam) : EuclideanSpace ℝ (Fin nB) → ℝ) := by
    funext z
    simp [InnerProductSpace.toDual_apply_apply]
  have hPair :
      HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ inner ℝ lam (c xB yN))
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
          (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN))
        xN := by
    -- Compose the nonbasic slice of `c` with the fixed linear functional `z ↦ ⟪λ, z⟫`.
    have hLinear :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam z)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam)
          (c xB xN) := by
      rw [hPairFunction]
      exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam) : EuclideanSpace ℝ (Fin nB) →L[ℝ] ℝ).hasFDerivAt
    have hSliceDeriv :
        fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN =
          (fderiv ℝ (Function.uncurry c) (xB, xN)).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN))) :=
      hConstraintSlice.fderiv
    have hPairRaw :
        HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ inner ℝ lam (c xB yN))
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
            ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
              (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))))
          xN := by
      change HasFDerivAt
        (((fun z : EuclideanSpace ℝ (Fin nB) ↦ inner ℝ lam z) ∘ fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN))
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
          ((fderiv ℝ (Function.uncurry c) (xB, xN)).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nB)) (EuclideanSpace ℝ (Fin nN)))))
        xN
      exact hLinear.comp xN hConstraintSlice
    simpa [hSliceDeriv, ContinuousLinearMap.comp_assoc] using hPairRaw
  have hPairGrad :
      HasGradientAt
        (fun yN : EuclideanSpace ℝ (Fin nN) ↦ inner ℝ lam (c xB yN))
        (Matrix.toEuclideanLin
          (((constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
          lam)
        xN := by
    -- Identify the derivative of the pairing term with the transpose nonbasic Jacobian block.
    have hDerivative :
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
          (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN)) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN))
            (Matrix.toEuclideanLin
              (((constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
              lam) := by
      ext u
      calc
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nB))) lam).comp
            (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN)) u)
            = inner ℝ (fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c xB yN) xN u) lam := by
                simp [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
                  real_inner_comm]
        _ = inner ℝ (Matrix.toEuclideanLin (constraintJacobianN c xB xN) u) lam := by
              rw [constraintJacobianN_apply]
        _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN))
              (Matrix.toEuclideanLin
                (((constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
                lam)) u := by
              simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
                (inner_toEuclideanLin_transpose_apply
                  (constraintJacobianN c xB xN) lam u).symm
    rw [hDerivative] at hPair
    simpa using hPair.hasGradientAt
  have hLagrangianGrad :
      HasGradientAt
        (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN - inner ℝ lam (c xB yN))
        (partialGradientN f xB xN -
          Matrix.toEuclideanLin
            (((constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
            lam)
        xN := by
    have hSub :
        HasFDerivAt
          (fun yN : EuclideanSpace ℝ (Fin nN) ↦ f xB yN - inner ℝ lam (c xB yN))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN)) (partialGradientN f xB xN) -
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN))
              (Matrix.toEuclideanLin
                (((constraintJacobianN c xB xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
                lam))
          xN := by
      -- Differentiate the nonbasic Lagrangian slice as a difference of the objective and pairing.
      exact hObjectiveGrad.hasFDerivAt.sub hPairGrad.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact hSub
  -- Convert the gradient identity back to `partialGradientN`.
  simpa [partialGradientN_eq] using hLagrangianGrad.gradient

/-- For a differentiable constraint and basic-variable map with neighborhood feasibility,
differentiating along the elimination graph gives the untransposed Jacobian relation
`(∂ c / ∂ x_B) * (∂ x_B / ∂ x_N) + (∂ c / ∂ x_N) = 0`. -/
lemma basicVariableConstraintJacobianRelation_untransposed
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (hxBMap : DifferentiableAt ℝ xBMap xN)
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (hConstraint : ∀ᶠ yN in nhds xN, reducedConstraint c xBMap yN = 0) :
    (constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN +
      constraintJacobianN c (xBMap xN) xN =
        0 := by
  let bN := (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis
  let bB := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis
  let graphMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB) × EuclideanSpace ℝ (Fin nN) := fun yN ↦ (xBMap yN, yN)
  have hGraph :
      HasFDerivAt graphMap
        ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN)))
        xN := by
    -- Differentiate the elimination graph `yN ↦ (xBMap yN, yN)`.
    change HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ (xBMap yN, yN))
      ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) xN
    exact hxBMap.hasFDerivAt.prodMk (hasFDerivAt_id xN)
  have hGraphDiff : DifferentiableAt ℝ graphMap xN := hGraph.differentiableAt
  have hReducedConstraintFDeriv :
      fderiv ℝ (reducedConstraint c xBMap) xN =
        (fderiv ℝ (Function.uncurry c) (xBMap xN, xN)).comp
          ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) := by
    have hEq : reducedConstraint c xBMap = ((Function.uncurry c) ∘ graphMap) := by
      exact (uncurryCompGraph_eq c xBMap).symm
    calc
      fderiv ℝ (reducedConstraint c xBMap) xN
          = fderiv ℝ (((Function.uncurry c) ∘ graphMap)) xN := by
              rw [← (Filter.EventuallyEq.of_eq hEq).fderiv_eq]
      _ = (fderiv ℝ (Function.uncurry c) (xBMap xN, xN)).comp
            (fderiv ℝ graphMap xN) := by
            simpa [graphMap] using
              (fderiv_comp (x := xN) (f := graphMap) (g := Function.uncurry c) hc hGraphDiff)
      _ = (fderiv ℝ (Function.uncurry c) (xBMap xN, xN)).comp
            ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) := by
            rw [hGraph.fderiv]
  have hConst :
      HasFDerivAt (reducedConstraint c xBMap) (0 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nB)) xN :=
    -- Neighborhood feasibility makes the reduced constraint derivative vanish.
    hasFDerivAt_zero_of_eventually_const (0 : EuclideanSpace ℝ (Fin nB)) hConstraint
  -- Convert the derivative identity on the graph into the matrix identity on Jacobian blocks.
  apply (Matrix.toLin bN bB).injective
  ext v i
  have hBasicMap :
      Matrix.toLin bN bB (basicVariableJacobian xBMap xN) v =
        fderiv ℝ xBMap xN v := by
    simpa only [bN, bB, Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      basicVariableJacobian_apply xBMap xN v
  have hConstraintBasic :
      Matrix.toLin bB bB (constraintJacobianB c (xBMap xN) xN)
          (Matrix.toLin bN bB (basicVariableJacobian xBMap xN) v) =
        fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) (xBMap xN) (fderiv ℝ xBMap xN v) := by
    rw [hBasicMap]
    simpa only [bB, Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      constraintJacobianB_apply c (xBMap xN) xN (fderiv ℝ xBMap xN v)
  have hConstraintNonbasic :
      Matrix.toLin bN bB (constraintJacobianN c (xBMap xN) xN) v =
        fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c (xBMap xN) yN) xN v := by
    simpa only [bN, bB, Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      constraintJacobianN_apply c (xBMap xN) xN v
  have hZeroApply :
      fderiv ℝ (reducedConstraint c xBMap) xN v = 0 := by
    rw [hConst.fderiv]
    simp
  have hChainApply :
      fderiv ℝ (reducedConstraint c xBMap) xN v =
        fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) (xBMap xN) (fderiv ℝ xBMap xN v) +
          fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c (xBMap xN) yN) xN v := by
    -- Evaluate the graph derivative through the already proved split-derivative lemma.
    calc
      fderiv ℝ (reducedConstraint c xBMap) xN v
          = fderiv ℝ (Function.uncurry c) (xBMap xN, xN)
              (((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) v) := by
                rw [hReducedConstraintFDeriv]
                simp [ContinuousLinearMap.comp_apply]
      _ = fderiv ℝ (Function.uncurry c) (xBMap xN, xN) (fderiv ℝ xBMap xN v, v) := by
            simp [ContinuousLinearMap.prod_apply]
      _ = fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) (xBMap xN) (fderiv ℝ xBMap xN v) +
            fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c (xBMap xN) yN) xN v := by
              simpa using
                uncurryConstraintFDeriv_apply_eq_sum
                  c (xBMap xN) xN (fderiv ℝ xBMap xN v) v hc
  have hVec :
      Matrix.toLin bN bB
          ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN +
            constraintJacobianN c (xBMap xN) xN)
          v =
        0 := by
    have hToLinAdd :
        Matrix.toLin bN bB
            ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN +
              constraintJacobianN c (xBMap xN) xN) =
          Matrix.toLin bN bB
              ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN) +
            Matrix.toLin bN bB (constraintJacobianN c (xBMap xN) xN) := by
      exact
        map_add
          (Matrix.toLin bN bB)
          ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN)
          (constraintJacobianN c (xBMap xN) xN)
    have hToLinAddApply :
        Matrix.toLin bN bB
            ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN +
              constraintJacobianN c (xBMap xN) xN)
            v =
          (Matrix.toLin bN bB
              ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN)) v +
            (Matrix.toLin bN bB (constraintJacobianN c (xBMap xN) xN)) v := by
      exact congrArg (fun L : EuclideanSpace ℝ (Fin nN) →ₗ[ℝ] EuclideanSpace ℝ (Fin nB) => L v) hToLinAdd
    calc
      Matrix.toLin bN bB
          ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN +
            constraintJacobianN c (xBMap xN) xN)
          v
          = (Matrix.toLin bN bB
              ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN)) v +
              (Matrix.toLin bN bB (constraintJacobianN c (xBMap xN) xN)) v := by
                exact hToLinAddApply
      _ = fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) (xBMap xN) (fderiv ℝ xBMap xN v) +
            fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c (xBMap xN) yN) xN v := by
              calc
                (Matrix.toLin bN bB
                    ((constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN)) v +
                    (Matrix.toLin bN bB (constraintJacobianN c (xBMap xN) xN)) v
                    =
                  Matrix.toLin bB bB (constraintJacobianB c (xBMap xN) xN)
                      (Matrix.toLin bN bB (basicVariableJacobian xBMap xN) v) +
                    (Matrix.toLin bN bB (constraintJacobianN c (xBMap xN) xN)) v := by
                      simpa using
                        (Matrix.toLin_mul_apply
                          (v₁ := bN) (v₂ := bB) (v₃ := bB)
                          (constraintJacobianB c (xBMap xN) xN)
                          (basicVariableJacobian xBMap xN)
                          v)
                _ = fderiv ℝ (fun yB : EuclideanSpace ℝ (Fin nB) ↦ c yB xN) (xBMap xN) (fderiv ℝ xBMap xN v) +
                      fderiv ℝ (fun yN : EuclideanSpace ℝ (Fin nN) ↦ c (xBMap xN) yN) xN v := by
                        rw [hConstraintBasic, hConstraintNonbasic]
      _ = 0 := by
            simpa [hChainApply] using hZeroApply
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin nB) => z i) hVec

/-- For a differentiable objective and basic-variable map, the reduced gradient is the nonbasic
partial gradient plus the contribution of the basic partial gradient through the transpose
Jacobian of the basic-variable map. -/
theorem reducedGradient_eq_partialGradientN_add_basicVariableContribution
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (hxBMap : DifferentiableAt ℝ xBMap xN)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN)) :
    reducedGradient f xBMap xN =
      partialGradientN f (xBMap xN) xN +
        Matrix.toEuclideanLin
          (((basicVariableJacobian xBMap xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
          (partialGradientB f (xBMap xN) xN) := by
  let graphMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB) × EuclideanSpace ℝ (Fin nN) := fun yN ↦ (xBMap yN, yN)
  have hGraph :
      HasFDerivAt graphMap
        ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN)))
        xN := by
    -- Differentiate the elimination graph used in the reduced objective.
    change HasFDerivAt (fun yN : EuclideanSpace ℝ (Fin nN) ↦ (xBMap yN, yN))
      ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) xN
    exact hxBMap.hasFDerivAt.prodMk (hasFDerivAt_id xN)
  have hGraphDiff : DifferentiableAt ℝ graphMap xN := hGraph.differentiableAt
  have hReducedObjectiveFDeriv :
      fderiv ℝ (reducedObjective f xBMap) xN =
        (fderiv ℝ (Function.uncurry f) (xBMap xN, xN)).comp
          ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) := by
    have hEq : reducedObjective f xBMap = ((Function.uncurry f) ∘ graphMap) := by
      exact (uncurryCompGraph_eq f xBMap).symm
    calc
      fderiv ℝ (reducedObjective f xBMap) xN
          = fderiv ℝ (((Function.uncurry f) ∘ graphMap)) xN := by
              rw [← (Filter.EventuallyEq.of_eq hEq).fderiv_eq]
      _ = (fderiv ℝ (Function.uncurry f) (xBMap xN, xN)).comp
            (fderiv ℝ graphMap xN) := by
            simpa [graphMap] using
              (fderiv_comp (x := xN) (f := graphMap) (g := Function.uncurry f) hf hGraphDiff)
      _ = (fderiv ℝ (Function.uncurry f) (xBMap xN, xN)).comp
            ((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) := by
            rw [hGraph.fderiv]
  have hReducedObjectiveDiff : DifferentiableAt ℝ (reducedObjective f xBMap) xN := by
    have hEq : reducedObjective f xBMap = ((Function.uncurry f) ∘ graphMap) := by
      exact (uncurryCompGraph_eq f xBMap).symm
    have hCompDiff : DifferentiableAt ℝ (((Function.uncurry f) ∘ graphMap)) xN := by
      exact (hf.comp (x := xN) (f := graphMap) hGraphDiff)
    exact hCompDiff.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hEq.symm)
  have hReducedGrad :
      HasGradientAt (reducedObjective f xBMap) (reducedGradient f xBMap xN) xN := by
    -- The reduced gradient is the gradient of the reduced objective by definition.
    simpa [reducedGradient_eq] using hReducedObjectiveDiff.hasGradientAt
  -- Compare both vectors through their inner-product functionals.
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN))).injective
  ext v
  calc
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN)) (reducedGradient f xBMap xN)) v
        = fderiv ℝ (reducedObjective f xBMap) xN v := by
            rw [hReducedGrad.hasFDerivAt.fderiv]
    _ = fderiv ℝ (Function.uncurry f) (xBMap xN, xN)
          (((fderiv ℝ xBMap xN).prod (1 : EuclideanSpace ℝ (Fin nN) →L[ℝ] EuclideanSpace ℝ (Fin nN))) v) := by
            rw [hReducedObjectiveFDeriv]
            simp [ContinuousLinearMap.comp_apply]
    _ = fderiv ℝ (Function.uncurry f) (xBMap xN, xN) (fderiv ℝ xBMap xN v, v) := by
          simp [ContinuousLinearMap.prod_apply]
    _ = inner ℝ (partialGradientB f (xBMap xN) xN) (fderiv ℝ xBMap xN v) +
          inner ℝ (partialGradientN f (xBMap xN) xN) v := by
            simpa using
              uncurryFDeriv_apply_eq_inner_partialGradients
                f (xBMap xN) xN (fderiv ℝ xBMap xN v) v hf
    _ = inner ℝ
          (Matrix.toEuclideanLin
            (((basicVariableJacobian xBMap xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
            (partialGradientB f (xBMap xN) xN))
          v +
          inner ℝ (partialGradientN f (xBMap xN) xN) v := by
            congr 1
            calc
              inner ℝ (partialGradientB f (xBMap xN) xN) (fderiv ℝ xBMap xN v)
                  = inner ℝ (partialGradientB f (xBMap xN) xN)
                      (Matrix.toEuclideanLin (basicVariableJacobian xBMap xN) v) := by
                        rw [basicVariableJacobian_apply]
              _ = inner ℝ
                    (Matrix.toEuclideanLin
                      (((basicVariableJacobian xBMap xN).transpose) :
                        Matrix (Fin nN) (Fin nB) ℝ)
                      (partialGradientB f (xBMap xN) xN))
                    v := by
                      symm
                      exact inner_toEuclideanLin_transpose_apply
                        (basicVariableJacobian xBMap xN)
                        (partialGradientB f (xBMap xN) xN)
                        v
    _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nN))
          (partialGradientN f (xBMap xN) xN +
            Matrix.toEuclideanLin
              (((basicVariableJacobian xBMap xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
              (partialGradientB f (xBMap xN) xN))) v := by
          simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, add_comm]

/-- For differentiable constraint and basic-variable maps, feasibility along the elimination graph
in a neighborhood implies the transposed Jacobian relation. -/
theorem basicVariableConstraintJacobianRelation
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (hxBMap : DifferentiableAt ℝ xBMap xN)
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (hConstraint : ∀ᶠ yN in nhds xN, reducedConstraint c xBMap yN = 0) :
    ((basicVariableJacobian xBMap xN).transpose *
        (constraintJacobianB c (xBMap xN) xN).transpose) +
      (constraintJacobianN c (xBMap xN) xN).transpose =
        0 := by
  have hUntransposed :
      (constraintJacobianB c (xBMap xN) xN) * basicVariableJacobian xBMap xN +
        constraintJacobianN c (xBMap xN) xN =
          0 :=
    basicVariableConstraintJacobianRelation_untransposed c xBMap xN hxBMap hc hConstraint
  simpa [Matrix.transpose_add, Matrix.transpose_mul] using congrArg Matrix.transpose hUntransposed

/-- For differentiable objective, constraint, and basic-variable maps with neighborhood feasibility
and an invertible basic constraint block, the reduced gradient is the nonbasic partial gradient
minus the correction obtained from the transposed constraint blocks. -/
theorem reducedGradient_eq_partialGradientN_sub_constraintTerm
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (hxBMap : DifferentiableAt ℝ xBMap xN)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (hConstraint : ∀ᶠ yN in nhds xN, reducedConstraint c xBMap yN = 0)
    (hNonsingular : IsUnit ((constraintJacobianB c (xBMap xN) xN).transpose)) :
    reducedGradient f xBMap xN =
      partialGradientN f (xBMap xN) xN -
        Matrix.toEuclideanLin
          ((((constraintJacobianN c (xBMap xN) xN).transpose) *
              ((constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) :
            Matrix (Fin nN) (Fin nB) ℝ)
          (partialGradientB f (xBMap xN) xN) := by
  let constraintB : Matrix (Fin nB) (Fin nB) ℝ :=
    (constraintJacobianB c (xBMap xN) xN).transpose
  let constraintN : Matrix (Fin nN) (Fin nB) ℝ :=
    (constraintJacobianN c (xBMap xN) xN).transpose
  let basicJacT : Matrix (Fin nN) (Fin nB) ℝ :=
    (basicVariableJacobian xBMap xN).transpose
  have hBasicRelation :
      basicJacT * constraintB + constraintN = 0 := by
    simpa [basicJacT, constraintB, constraintN] using
      basicVariableConstraintJacobianRelation c xBMap xN hxBMap hc hConstraint
  have hConstraintBUnit :
      IsUnit constraintB := by
    simpa [constraintB] using hNonsingular
  have hConstraintBDet :
      IsUnit constraintB.det :=
    (Matrix.isUnit_iff_isUnit_det constraintB).mp hConstraintBUnit
  have hBasicSolved :
      basicJacT = -(constraintN * constraintB⁻¹) := by
    have hMulRight :
        (basicJacT * constraintB + constraintN) * constraintB⁻¹ =
          (0 : Matrix (Fin nN) (Fin nB) ℝ) * constraintB⁻¹ := by
      have h :=
        congrArg (fun M : Matrix (Fin nN) (Fin nB) ℝ => M * constraintB⁻¹) hBasicRelation
      simpa using h
    have hExpanded :
        basicJacT * (constraintB * constraintB⁻¹) + constraintN * constraintB⁻¹ = 0 := by
      simpa [Matrix.add_mul, Matrix.mul_assoc, zero_mul]
        using hMulRight
    have hExpanded' :
        basicJacT + constraintN * constraintB⁻¹ = 0 := by
      have hMulId : constraintB * constraintB⁻¹ = 1 := Matrix.mul_nonsing_inv _ hConstraintBDet
      simpa [hMulId] using hExpanded
    exact eq_neg_of_add_eq_zero_left hExpanded'
  -- Substitute the solved transpose Jacobian relation into the graph chain rule.
  calc
    reducedGradient f xBMap xN
        = partialGradientN f (xBMap xN) xN +
            Matrix.toEuclideanLin basicJacT (partialGradientB f (xBMap xN) xN) := by
              simpa [basicJacT] using
                reducedGradient_eq_partialGradientN_add_basicVariableContribution
                  f xBMap xN hxBMap hf
    _ = partialGradientN f (xBMap xN) xN +
          Matrix.toEuclideanLin (-(constraintN * constraintB⁻¹))
            (partialGradientB f (xBMap xN) xN) := by
              rw [hBasicSolved]
    _ = partialGradientN f (xBMap xN) xN -
          Matrix.toEuclideanLin (constraintN * constraintB⁻¹)
            (partialGradientB f (xBMap xN) xN) := by
              simp [sub_eq_add_neg]
    _ = partialGradientN f (xBMap xN) xN -
          Matrix.toEuclideanLin
            ((((constraintJacobianN c (xBMap xN) xN).transpose) *
                ((constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) :
              Matrix (Fin nN) (Fin nB) ℝ)
            (partialGradientB f (xBMap xN) xN) := by
              simp [constraintB, constraintN]

/-- For differentiable objective, constraint, and basic-variable maps with neighborhood feasibility
and a multiplier satisfying the basic-block equation, the reduced gradient equals the gradient
of the reduced Lagrangian with that multiplier fixed. -/
theorem reducedGradient_eq_reducedLagrangianGradient
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xN : EuclideanSpace ℝ (Fin nN))
    (lam : EuclideanSpace ℝ (Fin nB))
    (hxBMap : DifferentiableAt ℝ xBMap xN)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (hConstraint : ∀ᶠ yN in nhds xN, reducedConstraint c xBMap yN = 0)
    (hMultiplier :
      partialGradientB f (xBMap xN) xN =
        Matrix.toEuclideanLin
          (((constraintJacobianB c (xBMap xN) xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
          lam) :
    reducedGradient f xBMap xN =
      gradient (reducedLagrangian f c lam xBMap) xN := by
  let _ := hxBMap
  let _ := hf
  let _ := hc
  let _ := hMultiplier
  -- The reduced constraint vanishes near `xN`, so the reduced Lagrangian agrees with the
  -- reduced objective there.
  have hEventually :
      reducedLagrangian f c lam xBMap =ᶠ[nhds xN] reducedObjective f xBMap := by
    filter_upwards [hConstraint] with yN hyN
    simp [reducedLagrangian, hyN]
  -- Transport the reduced gradient across this neighborhood equality.
  simpa [reducedGradient_eq] using hEventually.gradient_eq.symm

/-- If the basic constraint Jacobian is invertible, its transpose sends the reduced multiplier
to the basic partial gradient of the objective. -/
lemma basicConstraintTranspose_reducedMultiplier_eq_partialGradientB
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (hNonsingular : IsUnit ((constraintJacobianB c (xBMap xN) xN).transpose)) :
    Matrix.toEuclideanLin
      (((constraintJacobianB c (xBMap xN) xN).transpose) : Matrix (Fin nB) (Fin nB) ℝ)
      (reducedMultiplier f c xBMap xN) =
        partialGradientB f (xBMap xN) xN := by
  let A : Matrix (Fin nB) (Fin nB) ℝ := (constraintJacobianB c (xBMap xN) xN).transpose
  have hAUnit : IsUnit A := by
    simpa [A] using hNonsingular
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAUnit
  rw [reducedMultiplier_eq]
  change Matrix.toEuclideanLin A
      (Matrix.toEuclideanLin A⁻¹ (partialGradientB f (xBMap xN) xN)) =
    partialGradientB f (xBMap xN) xN
  have hCompose :
      Matrix.toEuclideanLin A
          (Matrix.toEuclideanLin A⁻¹ (partialGradientB f (xBMap xN) xN)) =
        Matrix.toEuclideanLin (A * A⁻¹) (partialGradientB f (xBMap xN) xN) := by
    -- Compose the two Euclidean matrix actions before cancelling the inverse.
    simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      (Matrix.toLin_mul_apply
        (v₁ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
        (v₂ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
        (v₃ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
        A A⁻¹ (partialGradientB f (xBMap xN) xN)).symm
  rw [hCompose, Matrix.mul_nonsing_inv A hdet]
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- For a differentiable objective and constraint and an invertible basic constraint block,
the basic partial gradient of the Lagrangian vanishes at the reduced multiplier. -/
theorem reducedMultiplier_partialGradientB_lagrangian_eq_zero
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (hNonsingular : IsUnit ((constraintJacobianB c (xBMap xN) xN).transpose)) :
    partialGradientB
        (fun yB yN ↦
          f yB yN - inner ℝ (reducedMultiplier f c xBMap xN) (c yB yN))
        (xBMap xN)
        xN =
      0 := by
  -- Rewrite the basic Lagrangian block and cancel it with the defining multiplier equation.
  rw [lagrangianPartialGradientB_eq
      (f := f)
      (c := c)
      (lam := reducedMultiplier f c xBMap xN)
      (xB := xBMap xN)
      (xN := xN)
      hf
      hc]
  rw [basicConstraintTranspose_reducedMultiplier_eq_partialGradientB f c xBMap xN hNonsingular]
  simp

/-- For differentiable objective, constraint, and basic-variable maps with neighborhood feasibility
and an invertible basic constraint block, the nonbasic partial gradient of the Lagrangian at
the reduced multiplier equals the reduced gradient. -/
theorem reducedMultiplier_partialGradientN_lagrangian_eq_reducedGradient
    (f : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → ℝ)
    (c : EuclideanSpace ℝ (Fin nB) → EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB))
    (xBMap : EuclideanSpace ℝ (Fin nN) → EuclideanSpace ℝ (Fin nB)) (xN : EuclideanSpace ℝ (Fin nN))
    (hxBMap : DifferentiableAt ℝ xBMap xN)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xBMap xN, xN))
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xBMap xN, xN))
    (hConstraint : ∀ᶠ yN in nhds xN, reducedConstraint c xBMap yN = 0)
    (hNonsingular : IsUnit ((constraintJacobianB c (xBMap xN) xN).transpose)) :
    partialGradientN
        (fun yB yN ↦
          f yB yN - inner ℝ (reducedMultiplier f c xBMap xN) (c yB yN))
        (xBMap xN)
        xN =
      reducedGradient f xBMap xN := by
  -- Compute the fixed-multiplier nonbasic slice and use the closed reduced-gradient formula.
  have hCompose :
      Matrix.toEuclideanLin
          (((constraintJacobianN c (xBMap xN) xN).transpose) : Matrix (Fin nN) (Fin nB) ℝ)
          (reducedMultiplier f c xBMap xN) =
        Matrix.toEuclideanLin
          ((((constraintJacobianN c (xBMap xN) xN).transpose) *
              ((constraintJacobianB c (xBMap xN) xN).transpose)⁻¹) :
            Matrix (Fin nN) (Fin nB) ℝ)
          (partialGradientB f (xBMap xN) xN) := by
    rw [reducedMultiplier_eq]
    -- Compose the nonbasic transpose block with the chosen inverse basic block.
    simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      (Matrix.toLin_mul_apply
        (v₁ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
        (v₂ := (EuclideanSpace.basisFun (Fin nB) ℝ).toBasis)
        (v₃ := (EuclideanSpace.basisFun (Fin nN) ℝ).toBasis)
        ((constraintJacobianN c (xBMap xN) xN).transpose)
        (((constraintJacobianB c (xBMap xN) xN).transpose)⁻¹)
        (partialGradientB f (xBMap xN) xN)).symm
  rw [lagrangianPartialGradientN_eq
      (f := f)
      (c := c)
      (lam := reducedMultiplier f c xBMap xN)
      (xB := xBMap xN)
      (xN := xN)
      hf
      hc]
  rw [hCompose]
  rw [reducedGradient_eq_partialGradientN_sub_constraintTerm
      f
      c
      xBMap
      xN
      hxBMap
      hf
      hc
      hConstraint
      hNonsingular]

end EqualityConstrained

end
