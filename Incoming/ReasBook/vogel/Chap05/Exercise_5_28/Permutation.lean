/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.VecPermutation

/-!
# Column-to-row permutation

The column-to-row permutation changes the vectorization order of a matrix.
Its permutation matrix acts by the forward reindexing on column vectors and
by the inverse reindexing on row vectors.
-/

public section

universe u

namespace Matrix

/-- The column-to-row reindexing permutation on `Fin (n_y * n_x)` obtained by
unflattening with `finProdFinEquiv.symm`, swapping the two coordinates, and
flattening again after identifying `n_x * n_y = n_y * n_x`. -/
abbrev columnToRowPerm (n_x n_y : ℕ) : Equiv.Perm (Fin (n_y * n_x)) :=
  Matrix.vecTransposePerm n_x n_y

/-- The column-to-row permutation matrix from Exercise 5.28, under the chapter's
column-stacking `Matrix.vec` convention. -/
abbrev columnToRowPermMatrix (R : Type u) [Zero R] [One R] (n_x n_y : ℕ) :
    Matrix (Fin (n_y * n_x)) (Fin (n_y * n_x)) R :=
  (Matrix.columnToRowPerm n_x n_y).permMatrix R

end Matrix

open scoped Matrix

/- vogel | Chap05.Exercise_5_28 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_28.Permutation
The column-to-row permutation uses the chapter's column-stacking `Matrix.vec` convention.
-/
#check (_root_.Matrix.vecTransposePerm :
  ∀ (n_x n_y : ℕ), Equiv.Perm (Fin (n_y * n_x)))

#check (_root_.Matrix.vecTransposePermMatrix :
  ∀ (R : Type u) [Zero R] [One R] (n_x n_y : ℕ),
    Matrix (Fin (n_y * n_x)) (Fin (n_y * n_x)) R)

#check (_root_.Matrix.vecTransposePermMatrix_mulVec :
  ∀ (R : Type u) [CommRing R] (n_x n_y : ℕ) (v : Fin (n_y * n_x) → R),
    Matrix.vecTransposePermMatrix R n_x n_y *ᵥ v = v ∘ Matrix.vecTransposePerm n_x n_y)

#check (_root_.Matrix.vecMul_vecTransposePermMatrix :
  ∀ (R : Type u) [CommRing R] (n_x n_y : ℕ) (v : Fin (n_y * n_x) → R),
    v ᵥ* Matrix.vecTransposePermMatrix R n_x n_y = v ∘ (Matrix.vecTransposePerm n_x n_y).symm)
