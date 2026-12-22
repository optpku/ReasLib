/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces
public import ReasLib.Analysis.Convex.MatrixPolyhedron

/-!
# Matrix presentations of coordinate polyhedra

The finite halfspace definition of a polyhedron in real coordinate space
is equivalent to being the feasible region of a matrix system `Ax ≤ b`.
Each row of the matrix is the normal of one of the defining halfspaces.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 20.
-/

public section

/-- Finite coordinate halfspaces and a single system of matrix inequalities
describe the same polyhedra. -/
theorem isPolyhedralConvexSet_iff_is_polyhedron {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C ↔ is_polyhedron C := by
  rw [isPolyhedralConvexSet_iff_exists_finite_halfspaces]
  have system (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
      (⋂ i, {x : Fin n → ℝ | x ⬝ᵥ A i ≤ b i}) = primal_feasible_region A b := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_primal_feasible_region_iff]
    change (∀ i, x ⬝ᵥ A i ≤ b i) ↔ ∀ i, A i ⬝ᵥ x ≤ b i
    simp_rw [dotProduct_comm x]
  constructor
  · rintro ⟨m, A, b, h⟩
    exact ⟨m, A, b, h.trans (system m A b)⟩
  · rintro ⟨m, A, b, h⟩
    exact ⟨m, A, b, h.trans (system m A b).symm⟩
