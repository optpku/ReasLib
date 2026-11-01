module

public import ReasLib.Optimization.Constraints.FeasibleSet

section

variable {n p : ℕ}

/- Definition 12.8. The polyhedral feasible set associated to the matrix inequality `A x ≤ b`. -/
#check (polyhedral_projection_feasible_set :
    Matrix (Fin p) (Fin n) ℝ → EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin n)))

/- Definition 12.8. Membership in the polyhedral feasible set means satisfying every row
inequality `A x ≤ b`. -/
#check (mem_polyhedral_projection_feasible_set :
    ∀ (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
      {x : EuclideanSpace ℝ (Fin n)},
      x ∈ polyhedral_projection_feasible_set A b ↔ ∀ i : Fin p, A.toEuclideanLin x i ≤ b i)

/- Definition 12.8. The polyhedral feasible set is exactly the set satisfying every row
inequality `A x ≤ b`. -/
#check (polyhedral_projection_feasible_set_eq_setOf :
    ∀ (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)),
      polyhedral_projection_feasible_set A b = {x | ∀ i : Fin p, A.toEuclideanLin x i ≤ b i})

end
