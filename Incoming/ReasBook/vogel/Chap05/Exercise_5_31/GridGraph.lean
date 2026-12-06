/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import ReasLib.Combinatorics.SimpleGraph.GridGraph
public import ReasLib.Combinatorics.SimpleGraph.Degree

/-!
# Interior grid graph for the discrete Laplacians

The Dirichlet and Neumann discrete Laplacians share the interior `n_y × n_x` grid,
the box product of two finite path graphs with the row coordinate first. Adjacency
is decidable in the paths and the grid, vertex degrees add across the two factors,
and the grid is connected when both side lengths are positive.
-/

public section

universe u

/- vogel | Chap05.Exercise_5_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_31.GridGraph
The interior path-product grid graph shared by the Dirichlet and Neumann discrete Laplacians. -/
#check (_root_.Matrix.gridGraph : ∀ (n_x n_y : ℕ), SimpleGraph (Fin n_y × Fin n_x))

/- Adjacency on finite path graphs is decidable. -/
#check (_root_.SimpleGraph.instDecidableRelPathGraphAdj :
  ∀ (n : ℕ), DecidableRel (SimpleGraph.pathGraph n).Adj)

/- Adjacency on the product grid graph is decidable. -/
#check (_root_.Matrix.instDecidableRelGridGraphAdj :
  ∀ (n_x n_y : ℕ), DecidableRel (Matrix.gridGraph n_x n_y).Adj)

/- The degree of a fixed vertex is independent of the finite enumeration of its neighbor set. -/
#check (_root_.SimpleGraph.degree_eq_of_neighborFintype :
  ∀ {V : Type u} (G : SimpleGraph V) (v : V) (inst₁ inst₂ : Fintype (G.neighborSet v)),
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂)

/- The degree of a grid vertex is the sum of its two path-graph degrees. -/
#check (_root_.Matrix.gridGraph_degree :
  ∀ (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x),
    (Matrix.gridGraph n_x n_y).degree (j, i) =
      (SimpleGraph.pathGraph n_y).degree j + (SimpleGraph.pathGraph n_x).degree i)

/- The product grid graph is connected when both side lengths are positive. -/
#check (_root_.Matrix.gridGraph_connected :
  ∀ {n_x n_y : ℕ}, 0 < n_x → 0 < n_y → (Matrix.gridGraph n_x n_y).Connected)

namespace Matrix

/-- The degree of a fixed vertex is independent of the finite enumeration of its neighbor set. -/
theorem degree_eq_of_neighborFintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ :=
  SimpleGraph.degree_eq_of_neighborFintype G v inst₁ inst₂

/-- The degree of a grid vertex is the sum of its two path-graph degrees. -/
theorem gridGraph_degree_boxProd (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x) :
    (gridGraph n_x n_y).degree (j, i) =
      (SimpleGraph.pathGraph n_y).degree j + (SimpleGraph.pathGraph n_x).degree i :=
  Matrix.gridGraph_degree n_x n_y j i

end Matrix
