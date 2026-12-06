/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.VecPermutation

/-!
# Column-to-row permutation matrix entries

This module records the entry formula for the complex column-to-row permutation matrix.
-/

/- vogel | Chap05.Exercise_5_28 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_28
The entries of `Matrix.vecTransposePermMatrix` are the Kronecker-delta values
determined by `Matrix.vecTransposePerm`.
-/
#check (_root_.Matrix.vecTransposePermMatrix_apply :
  ∀ (n_x n_y : ℕ) (i j : Fin (n_y * n_x)),
    Matrix.vecTransposePermMatrix ℂ n_x n_y i j =
      if j = Matrix.vecTransposePerm n_x n_y i then 1 else 0)
