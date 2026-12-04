module

public import ReasLib.Analysis.Convex.Polyhedral.CoordinateHalfspaces
public import ReasLib.Analysis.Convex.MatrixPolyhedron

public section

/-- Finite coordinate halfspaces and a single system of matrix inequalities
describe the same polyhedra. -/
theorem isPolyhedralConvexSet_iff_is_polyhedron {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsPolyhedralConvexSet n C ↔ is_polyhedron C := by
  rw [isPolyhedralConvexSet_iff_exists_finite_halfspaces]
  have system (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
      (⋂ i, {x : Fin n → ℝ | x ⬝ᵥ A i ≤ b i}) = primal_feasible_region A b := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, mem_primal_feasible_region_iff]
    change (∀ i, x ⬝ᵥ A i ≤ b i) ↔ ∀ i, A i ⬝ᵥ x ≤ b i
    simp_rw [dotProduct_comm x]
  constructor
  · rintro ⟨m, A, b, h⟩
    exact ⟨m, A, b, h.trans (system m A b)⟩
  · rintro ⟨m, A, b, h⟩
    exact ⟨m, A, b, h.trans (system m A b).symm⟩
