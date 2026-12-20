/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Rectangular grid graphs

The rectangular grid `gridGraph n_x n_y` is the Cartesian product of two finite
path graphs, with vertices indexed by row and column. The degree at a grid vertex
is the sum of the degrees in the two path factors, and the grid is connected when
both dimensions are positive. The path lemmas bound the degree by two, and by one
at the first vertex.
-/

public section

namespace SimpleGraph

/-- Adjacency in the path graph on `Fin n` is decidable. -/
noncomputable instance instDecidableRelPathGraphAdj (n : ℕ) :
    DecidableRel (pathGraph n).Adj := by
  classical
  infer_instance

/-- Every vertex of a finite path graph has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  classical
  cases n with
  | zero =>
      exact Fin.elim0 v
  | succ n =>
      have hpath :
          (SimpleGraph.pathGraph (n + 1)).degree v ≤ (SimpleGraph.cycleGraph (n + 1)).degree v := by
        exact SimpleGraph.degree_le_of_le
          (G := SimpleGraph.pathGraph (n + 1))
          (H := SimpleGraph.cycleGraph (n + 1))
          (v := v)
          SimpleGraph.pathGraph_le_cycleGraph
      cases n with
      | zero =>
          exact hpath.trans (by simp [SimpleGraph.cycleGraph_one_eq_bot])
      | succ n =>
          refine hpath.trans ?_
          rw [SimpleGraph.cycleGraph_degree_two_le]
          exact Finset.card_le_two

/-- The origin vertex of a nonempty path graph has at most one
neighbor. -/
theorem degree_pathGraph_zero_le_one {n : ℕ} (hn : 0 < n) :
    (SimpleGraph.pathGraph n).degree ⟨0, hn⟩ ≤ 1 := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  cases m with
  | zero =>
      have hzero : (SimpleGraph.pathGraph 1).degree (0 : Fin 1) = 0 := by
        exact SimpleGraph.degree_eq_zero_of_subsingleton
          (G := SimpleGraph.pathGraph 1)
          (v := (0 : Fin 1))
      have horigin : (⟨0, hn⟩ : Fin 1) = 0 := by
        ext
        simp
      rw [horigin, hzero]
      exact Nat.zero_le 1
  | succ m =>
      have hdegree : (SimpleGraph.pathGraph (m + 2)).degree (0 : Fin (m + 2)) = 1 := by
        rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
        refine ⟨1, ?_, ?_⟩
        · simp [SimpleGraph.pathGraph_adj]
        · intro w hw
          rw [SimpleGraph.pathGraph_adj] at hw
          rcases hw with hw | hw
          · simpa [Fin.ext_iff] using hw.symm
          · exact (Nat.succ_ne_zero _ hw).elim
      exact hdegree.le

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
    ⟨SimpleGraph.connected_pathGraph_add_one n, SimpleGraph.connected_pathGraph_add_one m⟩

end Matrix
