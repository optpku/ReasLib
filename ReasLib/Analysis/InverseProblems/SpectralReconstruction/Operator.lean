/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Spectral-filter reconstruction operator

The square reconstruction matrix weights singular directions by the filter
evaluated at squared singular values and divided by the singular values.
This matrix induces a continuous linear endomorphism of Euclidean space.
-/

public section

noncomputable section

open scoped Matrix

namespace FilterRegularization

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The square finite-dimensional spectral-filter reconstruction matrix for factors `U` and `V`,
singular-value data `s`, filter `w`, and parameter `α`. When `U` and `V` are orthogonal SVD
factors, the diagonal entries `w α (s i ^ 2) / s i` weight the singular directions. -/
@[expose]
def reconstructionMatrix (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    Matrix n n ℝ :=
  V * Matrix.diagonal (fun i ↦ w α (s i ^ 2) / s i) * Uᵀ

/-- The spectral-filter reconstruction matrix is the product of `V`, the diagonal matrix with
entries `w α (s i ^ 2) / s i`, and the transpose of `U`. -/
theorem reconstructionMatrix_def
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    reconstructionMatrix U V s w α =
      V * Matrix.diagonal (fun i ↦ w α (s i ^ 2) / s i) * Uᵀ := by
  unfold reconstructionMatrix
  rfl

/-- The square finite-dimensional spectral-filter reconstruction operator on `EuclideanSpace`
is the continuous linear endomorphism induced by `reconstructionMatrix U V s w α`. -/
@[expose]
def reconstruction (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin (reconstructionMatrix U V s w α)

/-- Applying the spectral-filter reconstruction to a datum `d` agrees with the action of
`reconstructionMatrix U V s w α` on `d` through `Matrix.toEuclideanLin`. -/
theorem reconstruction_apply
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ)
    (d : EuclideanSpace ℝ n) :
    reconstruction U V s w α d = Matrix.toEuclideanLin (reconstructionMatrix U V s w α) d := by
  unfold reconstruction
  rfl

end FilterRegularization
