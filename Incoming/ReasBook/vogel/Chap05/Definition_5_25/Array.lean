/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Vec

/-!
# Column-stacked matrix vectorization

Column-stacked vectorization indexes entries by column and then row. Applying
`Matrix.of` with the indices swapped reconstructs the matrix, and vectorizing
that reconstruction recovers the original array.
-/

universe u

/- vogel | Chap05.Definition_5_25 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_25.Array -/
#check (_root_.Matrix.of_vec :
  ∀ {α : Type u} {n_x n_y : ℕ} (c : Matrix (Fin n_x) (Fin n_y) α),
    Matrix.of (fun i j ↦ c.vec (j, i)) = c)

#check (_root_.Matrix.vec_of_swap :
  ∀ {α : Type u} {n_x n_y : ℕ} (v : Fin n_y × Fin n_x → α),
    Matrix.vec (Matrix.of fun i j ↦ v (j, i)) = v)
