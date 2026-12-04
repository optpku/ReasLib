/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature

/-!
# Hessian matrix witnesses

`HasHessianMatrixAt f x H` asserts that the Euclidean operator represented by `H`
is the Fréchet derivative of the gradient of `f` at `x`. Such a witness implies
differentiability of the gradient. Uniqueness of the derivative identifies the
witness with `ConvexAnalysis.hessian f x` and its operator with `hessianAt f x`.

## References

* For the canonical Hessian matrix, see Wenyu Sun and Ya-Xiang Yuan,
  *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

@[expose] public section

noncomputable section

variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- `HasHessianMatrixAt f x H` means that `H` is the Euclidean matrix representing the Hessian of
`f` at `x`, so `Matrix.toEuclideanCLM H` is the derivative of `gradient f` at `x`. -/
def HasHessianMatrixAt (f : Point → ℝ) (x : Point) (H : MatrixN) : Prop :=
  HasFDerivAt (gradient f)
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H) x

namespace HasHessianMatrixAt

/-- A Hessian matrix witness makes `gradient f` differentiable at the base point. -/
theorem differentiableAt {f : Point → ℝ} {x : Point} {H : MatrixN}
    (h : HasHessianMatrixAt f x H) :
    DifferentiableAt ℝ (gradient f) x := by
  exact
    (show HasFDerivAt (gradient f)
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H) x from h).differentiableAt

/-- A Hessian matrix witness agrees with the canonical Chapter 3 Hessian matrix owner
`ConvexAnalysis.hessian`. -/
theorem eq_hessianMatrixAt {f : Point → ℝ} {x : Point} {H : MatrixN}
    (h : HasHessianMatrixAt f x H) :
    H = ConvexAnalysis.hessian f x := by
  have hunique :
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H) = hessianAt f x := by
    simpa [HasHessianMatrixAt, hessianAt] using
      (show HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H) x from h).unique
        (h.differentiableAt.hasFDerivAt)
  rw [ConvexAnalysis.hessian]
  simpa using congrArg
    (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point).symm hunique

/-- Converting the Hessian matrix witness back to a continuous linear map recovers the canonical
Hessian owner `hessianAt f x`. -/
theorem toEuclideanCLM_eq_hessianAt {f : Point → ℝ} {x : Point} {H : MatrixN}
    (h : HasHessianMatrixAt f x H) :
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) H) = hessianAt f x := by
  rw [h.eq_hessianMatrixAt]
  exact ConvexAnalysis.toEuclideanCLM_hessian f x

end HasHessianMatrixAt

end
