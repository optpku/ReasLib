/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Combinatorics.SimpleGraph.GridLaplacian

/-!
# The Dirichlet interior grid graph

The interior grid is a product of two paths. Its graph Laplacian diagonal
records the vertex degree, which is the sum of the two path degrees.
-/

/-
vogel | Chap05.Exercise_5_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_31
The diagonal of the interior grid Laplacian records the vertex degree.
-/
#check (_root_.Matrix.gridGraph_lapMatrix_apply_self :
  ∀ (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x),
    (_root_.Matrix.gridGraph n_x n_y).lapMatrix ℝ ji ji =
      (_root_.Matrix.gridGraph n_x n_y).degree ji)

/- The interior path-product grid used by the Dirichlet Laplacian. -/
#check (_root_.Matrix.gridGraph : (n_x n_y : ℕ) → SimpleGraph (Fin n_y × Fin n_x))

/- The degree of the grid is the sum of the degrees in its two path factors. -/
#check (_root_.Matrix.gridGraph_degree :
  ∀ (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x),
    (_root_.Matrix.gridGraph n_x n_y).degree (j, i) =
      (SimpleGraph.pathGraph n_y).degree j + (SimpleGraph.pathGraph n_x).degree i)
