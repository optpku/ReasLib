module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

public section

namespace SimpleGraph

/-- Adjacency in the path graph on `Fin n` is decidable. -/
noncomputable instance instDecidableRelPathGraphAdj (n : ℕ) :
    DecidableRel (pathGraph n).Adj := by
  classical
  infer_instance

end SimpleGraph

namespace Matrix

/-- The interior `n_y × n_x` grid graph for the Dirichlet and Neumann discrete Laplacians is the
box product of the path graphs on `Fin n_y` and `Fin n_x`, with the row coordinate first. -/
abbrev gridGraph (n_x n_y : ℕ) : SimpleGraph (Fin n_y × Fin n_x) :=
  SimpleGraph.pathGraph n_y □ SimpleGraph.pathGraph n_x

/-- Adjacency in the rectangular path-product grid graph is decidable. -/
noncomputable instance instDecidableRelGridGraphAdj (n_x n_y : ℕ) :
    DecidableRel (gridGraph n_x n_y).Adj := by
  classical
  infer_instance

/-- The degree of a grid vertex `(j, i)` is the sum of the degrees of `j` and `i` in the
row- and column-coordinate path graphs, respectively. -/
theorem gridGraph_degree (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x) :
    (gridGraph n_x n_y).degree (j, i) =
      (SimpleGraph.pathGraph n_y).degree j + (SimpleGraph.pathGraph n_x).degree i := by
  simpa [gridGraph] using
    (SimpleGraph.degree_boxProd
      (G := SimpleGraph.pathGraph n_y)
      (H := SimpleGraph.pathGraph n_x)
      (x := (j, i)))

/-- The rectangular path-product grid graph is connected when both side lengths are positive. -/
theorem gridGraph_connected {n_x n_y : ℕ} (h_x : 0 < n_x) (h_y : 0 < n_y) :
    (gridGraph n_x n_y).Connected := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h_x) with ⟨m, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h_y) with ⟨n, rfl⟩
  exact (SimpleGraph.connected_boxProd).2
    ⟨SimpleGraph.pathGraph_connected n, SimpleGraph.pathGraph_connected m⟩

end Matrix
