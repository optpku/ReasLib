/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralReconstruction.Operator

/-!
# Spectral-filter reconstruction in an SVD basis

The reconstruction matrix in an orthogonal SVD basis induces a continuous
linear operator on Euclidean space. The reconstruction formula and its
pointwise action are also available under the source names.
-/

public section

noncomputable section

open scoped Matrix

namespace FilterRegularization

universe u

/- vogel | Chap01.Remark_1_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap01.Remark_1_2.Operator -/
#check (@_root_.FilterRegularization.reconstruction :
  ∀ {n : Type u} [Fintype n] [DecidableEq n],
    Matrix n n ℝ → Matrix n n ℝ → (n → ℝ) → (ℝ → ℝ → ℝ) → ℝ →
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)

#check (@_root_.FilterRegularization.reconstructionMatrix :
  ∀ {n : Type u} [Fintype n] [DecidableEq n],
    Matrix n n ℝ → Matrix n n ℝ → (n → ℝ) → (ℝ → ℝ → ℝ) → ℝ → Matrix n n ℝ)

#check (@_root_.FilterRegularization.reconstructionMatrix_def :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ),
    _root_.FilterRegularization.reconstructionMatrix U V s w α =
      V * Matrix.diagonal (fun i ↦ w α (s i ^ 2) / s i) * Uᵀ)

#check (@_root_.FilterRegularization.reconstruction_apply :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ)
    (d : EuclideanSpace ℝ n),
    _root_.FilterRegularization.reconstruction U V s w α d =
      Matrix.toEuclideanLin (_root_.FilterRegularization.reconstructionMatrix U V s w α) d)

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The square finite-dimensional spectral-filter reconstruction matrix in an
orthogonal SVD basis. -/
@[expose]
def operatorMatrix (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    Matrix n n ℝ :=
  _root_.FilterRegularization.reconstructionMatrix U V s w α

/-- The defining formula for `FilterRegularization.operatorMatrix`. -/
theorem operatorMatrix_def
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    operatorMatrix U V s w α =
      V * Matrix.diagonal (fun i ↦ w α (s i ^ 2) / s i) * Uᵀ := by
  exact _root_.FilterRegularization.reconstructionMatrix_def U V s w α

/-- The square finite-dimensional spectral-filter reconstruction operator in
`EuclideanSpace`, induced by `FilterRegularization.operatorMatrix`. -/
@[expose]
def operator (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  _root_.FilterRegularization.reconstruction U V s w α

/-- Applying `FilterRegularization.operator` agrees with applying
`FilterRegularization.operatorMatrix` through `Matrix.toEuclideanLin`. -/
theorem operator_apply
    (U V : Matrix n n ℝ) (s : n → ℝ) (w : ℝ → ℝ → ℝ) (α : ℝ)
    (d : EuclideanSpace ℝ n) :
    operator U V s w α d = Matrix.toEuclideanLin (operatorMatrix U V s w α) d := by
  exact _root_.FilterRegularization.reconstruction_apply U V s w α d

end FilterRegularization
