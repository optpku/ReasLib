/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NonnegativeRank
public import ReasLib.Optimization.LinearProgramming

/-!
# Nonnegative rank of slack matrices

Positive row and column scalings and permutations preserve the nonnegative rank of
a slack matrix. If a polytope is described both as the convex hull of a list of
vertices and by a system of linear inequalities, each listed vertex satisfies
the system.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.10.
-/

public section

open Matrix
open scoped Matrix NonnegativeRankNotation

/-- Two slack matrices that differ only by row and column permutations together with
positive row and column scalings have the same nonnegative rank. -/
theorem nonnegative_rank_slack_matrix_eq_of_scaling_reindex
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (A' : Matrix (Fin m) (Fin n) ℝ)
    (b' : Fin m → ℝ)
    (vertices' : Fin p → Fin n → ℝ)
    (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin p))
    (r : Fin m → ℝ)
    (c : Fin p → ℝ)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (hS_nonneg : 0 ≤ slack_matrix A b vertices)
    (hscaled :
      slack_matrix A' b' vertices' =
        diagonal r * (slack_matrix A b vertices).reindex σ τ * diagonal c) :
    rank₊
      ⟨slack_matrix A' b' vertices', by
        rw [hscaled]
        exact Matrix.diagonal_mul_reindex_mul_diagonal_nonneg_of_pos
          (slack_matrix A b vertices) σ τ r c hS_nonneg hr hc⟩ =
      rank₊ ⟨slack_matrix A b vertices, hS_nonneg⟩ := by
  have htransport := nonnegative_rank_eq_of_scaling_reindex
    ⟨slack_matrix A b vertices, hS_nonneg⟩ σ τ r c hr hc
  refine Eq.trans ?_ htransport
  exact congrArg nonnegative_rank (Subtype.ext hscaled)

/-- If `P` is both the convex hull of the listed vertices and the polyhedron `A x ≤ b`, then each
listed vertex satisfies `A x ≤ b`. -/
theorem vertices_feasible_of_polytope_description
    {m n p : ℕ}
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (hP_vertices : P = convexHull ℝ (Set.range vertices))
    (hP_system : P = primal_feasible_region A b) :
    ∀ j, A *ᵥ vertices j ≤ b := by
  have hvertices : ∀ j, A *ᵥ vertices j ≤ b := by
    intro j
    have hj : vertices j ∈ convexHull ℝ (Set.range vertices) :=
      (subset_convexHull ℝ (Set.range vertices)) (Set.mem_range_self j)
    rw [← hP_vertices, hP_system] at hj
    exact (mem_primal_feasible_region_iff A b (vertices j)).mp hj
  exact hvertices

end
