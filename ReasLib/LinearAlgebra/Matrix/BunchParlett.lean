/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ReasLib.LinearAlgebra.Matrix.UnitLowerTriangular

/-!
# Bunch–Parlett spectral regularization

A spectral setup supplies a factorization `G = L D Lᵀ` with unit lower triangular
`L` and symmetric `D` made up of contiguous blocks of size one or two. In the
orthogonal diagonalization of `D`, the regularization replaces each eigenvalue by
its absolute value raised to a common positive floor if needed.

The module specifies the linear system for the regularized step and two direction
equations. One uses a scaled eigenvector for the smallest eigenvalue, and the
other sums the eigenvectors for nonpositive eigenvalues.
-/

@[expose] public section

noncomputable section

namespace Matrix.BunchParlett

variable {n : ℕ}

/-- A Bunch–Parlett pivot partition of `D` labels its contiguous diagonal blocks
monotonically after the pivot permutation has been fixed. Each block has one or two
indices, and entries across distinct blocks vanish. -/
structure BlockDiagonal (D : Matrix (Fin n) (Fin n) ℝ) where
  blockCount : ℕ
  blockOf : Fin n → Fin blockCount
  blockOf_monotone : Monotone blockOf
  block_card_eq_one_or_two :
    ∀ b : Fin blockCount,
      (Finset.univ.filter fun i ↦ blockOf i = b).card = 1 ∨
        (Finset.univ.filter fun i ↦ blockOf i = b).card = 2
  zero_of_ne_block : ∀ ⦃i j : Fin n⦄, blockOf i ≠ blockOf j → D i j = 0

/-- The indices assigned to the diagonal block with label `b`. -/
def BlockDiagonal.blockIndices {D : Matrix (Fin n) (Fin n) ℝ}
    (partition : BlockDiagonal D) (b : Fin partition.blockCount) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ partition.blockOf i = b

/-- The Bunch–Parlett regularized eigenvalue is the absolute value of the given eigenvalue
raised to the floor `max (ε * n * |eigenvalues maxAbsIndex|) ε`, where `ε` is the
machine-precision parameter. In a spectral setup, the selected eigenvalue has maximal
absolute value. -/
def regularizedEigenvalue
    (ε : ℝ) (eigenvalues : Fin n → ℝ) (maxAbsIndex : Fin n) (j : Fin n) : ℝ :=
  max (|eigenvalues j|) (max (ε * (n : ℝ) * |eigenvalues maxAbsIndex|) ε)

/-- The diagonal matrix of Bunch–Parlett eigenvalues regularized at machine precision `ε`. -/
def regularizedSpectrum
    (ε : ℝ) (eigenvalues : Fin n → ℝ) (maxAbsIndex : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (regularizedEigenvalue ε eigenvalues maxAbsIndex)

/-- The regularized matrix `U Λ̄ Uᵀ` conjugates the diagonal spectrum regularized at
machine precision `ε` by the supplied eigenvector matrix `U`. -/
def regularizedMatrix
    (U : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (eigenvalues : Fin n → ℝ)
    (maxAbsIndex : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  U * regularizedSpectrum ε eigenvalues maxAbsIndex * U.transpose

/-- The indices of the nonpositive eigenvalues used in the eigenvector-sum direction. -/
def nonpositiveEigenvalueIndices (eigenvalues : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ eigenvalues j ≤ 0

/-- An index belongs to the nonpositive spectrum exactly when its eigenvalue is at most zero. -/
theorem mem_nonpositiveEigenvalueIndices (eigenvalues : Fin n → ℝ) (j : Fin n) :
    j ∈ nonpositiveEigenvalueIndices eigenvalues ↔ eigenvalues j ≤ 0 := by
  simp only [nonpositiveEigenvalueIndices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The data for constructing a Bunch–Parlett descent pair consist of a factorization
`G = L D Lᵀ` with unit lower triangular `L` and symmetric block diagonal `D`, an
orthogonal spectral decomposition of `D` with an index of maximal absolute eigenvalue,
a gradient `g`, and a positive machine-precision parameter `ε`. -/
structure SpectralSetup where
  G : Matrix (Fin n) (Fin n) ℝ
  g : EuclideanSpace ℝ (Fin n)
  ε : ℝ
  L : Matrix (Fin n) (Fin n) ℝ
  D : Matrix (Fin n) (Fin n) ℝ
  U : Matrix (Fin n) (Fin n) ℝ
  eigenvalues : Fin n → ℝ
  maxAbsIndex : Fin n
  ε_pos : 0 < ε
  L_unitLowerTriangular : L.IsUnitLowerTriangular
  D_symmetric : Matrix.IsSymm D
  D_blockDiagonal : BlockDiagonal D
  U_orthogonal : U ∈ Matrix.orthogonalGroup (Fin n) ℝ
  factorization : G = L * D * L.transpose
  spectral : D = U * Matrix.diagonal eigenvalues * U.transpose
  maxAbs_spec : ∀ j, |eigenvalues j| ≤ |eigenvalues maxAbsIndex|

namespace SpectralSetup

variable (setup : SpectralSetup (n := n))

/-- The orthogonal eigenvector matrix `U` satisfies `U Uᵀ = 1`. -/
theorem mul_transpose_eq_one :
    setup.U * setup.U.transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp setup.U_orthogonal

/-- The orthogonal eigenvector matrix `U` satisfies `Uᵀ U = 1`. -/
theorem transpose_mul_eq_one :
    setup.U.transpose * setup.U = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp setup.U_orthogonal

/-- The coefficient matrix for the regularized step replaces `D` in `L D Lᵀ`
by the regularized matrix from the supplied spectral data. -/
def regularizedSystemMatrix : Matrix (Fin n) (Fin n) ℝ :=
  setup.L * regularizedMatrix setup.U setup.ε setup.eigenvalues setup.maxAbsIndex *
    setup.L.transpose

end SpectralSetup

/-- A regularized Bunch–Parlett step solves `L D̄ Lᵀ s = -g` in coordinates, where
`D̄ = U Λ̄ Uᵀ` uses the regularized diagonal spectrum. -/
structure Step (setup : SpectralSetup (n := n)) where
  step : EuclideanSpace ℝ (Fin n)
  equation :
    setup.regularizedSystemMatrix.mulVec (WithLp.ofLp step) = -WithLp.ofLp setup.g

/-- Package a verified coordinate solution of the regularized system with right-hand
side `-g` as a Euclidean Bunch–Parlett step. -/
def Step.ofCoordinates {setup : SpectralSetup (n := n)} (x : Fin n → ℝ)
    (h : setup.regularizedSystemMatrix.mulVec x = -WithLp.ofLp setup.g) : Step setup where
  step := WithLp.toLp 2 x
  equation := h

/-- A smallest-eigenvalue direction uses a column of `U` corresponding to the smallest
eigenvalue `λ` of `D`. The column is an eigenvector of unit finite sup norm, and
`Lᵀ d` in coordinates is that column scaled by `±√|min λ 0|`. -/
structure SmallestEigenvalueDirection (setup : SpectralSetup (n := n)) where
  direction : EuclideanSpace ℝ (Fin n)
  minIndex : Fin n
  sign : ℝ
  sign_spec : sign = 1 ∨ sign = -1
  smallest_spec : ∀ j, setup.eigenvalues minIndex ≤ setup.eigenvalues j
  column_eigenvector_eq :
    setup.D.mulVec (Matrix.col setup.U minIndex) =
      setup.eigenvalues minIndex • Matrix.col setup.U minIndex
  column_unit : ‖Matrix.col setup.U minIndex‖ = 1
  direction_eq :
    Matrix.mulVec (Matrix.transpose setup.L) (WithLp.ofLp direction) =
      (sign * Real.sqrt (|min (setup.eigenvalues minIndex) 0|)) • Matrix.col setup.U minIndex

/-- The signed, square-root-scaled eigenvector on the right-hand side of the
smallest-eigenvalue direction equation. -/
def SmallestEigenvalueDirection.rhs {setup : SpectralSetup (n := n)}
    (witness : SmallestEigenvalueDirection setup) : Fin n → ℝ :=
  (witness.sign * Real.sqrt (|min (setup.eigenvalues witness.minIndex) 0|)) •
    Matrix.col setup.U witness.minIndex

/-- A nonpositive-eigenvector-sum direction has `Lᵀ d` in coordinates equal to the signed
sum of columns of `U` with nonpositive eigenvalues. Each column of `U` is an eigenvector
of `D` with unit finite sup norm. -/
structure NonpositiveEigenvectorSumDirection (setup : SpectralSetup (n := n)) where
  direction : EuclideanSpace ℝ (Fin n)
  sign : ℝ
  sign_spec : sign = 1 ∨ sign = -1
  column_eigenvector_eq :
    ∀ j, setup.D.mulVec (Matrix.col setup.U j) = setup.eigenvalues j • Matrix.col setup.U j
  column_unit : ∀ j, ‖Matrix.col setup.U j‖ = 1
  direction_eq :
    Matrix.mulVec (Matrix.transpose setup.L) (WithLp.ofLp direction) =
      sign • Finset.sum (nonpositiveEigenvalueIndices setup.eigenvalues) (Matrix.col setup.U)

/-- The signed sum of the eigenvector columns belonging to nonpositive eigenvalues. -/
def NonpositiveEigenvectorSumDirection.rhs {setup : SpectralSetup (n := n)}
    (witness : NonpositiveEigenvectorSumDirection setup) : Fin n → ℝ :=
  witness.sign • Finset.sum (nonpositiveEigenvalueIndices setup.eigenvalues) (Matrix.col setup.U)

end Matrix.BunchParlett
