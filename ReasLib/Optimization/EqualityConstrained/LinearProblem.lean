module

public import ReasLib.Optimization.Constraints.LinearEquality

@[expose] public section

noncomputable section

open Matrix
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- A linearly equality-constrained optimization problem on `Point` with constraint system
`Aᵀ x = b`. -/
structure LinearEqualityConstrainedProblem (n m : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  constraintMatrix : Matrix (Fin n) (Fin m) ℝ
  constraintTarget : EuclideanSpace ℝ (Fin m)

namespace LinearEqualityConstrainedProblem

/-- The feasible set of `problem` consists of the points satisfying `Aᵀ x = b`. -/
def feasibleSet (problem : LinearEqualityConstrainedProblem n m) : Set Point :=
  linearlyConstrainedFeasibleSet problem.constraintMatrix problem.constraintTarget

/-- Feasibility in `problem` is membership in `problem.feasibleSet`. -/
instance : Membership Point (LinearEqualityConstrainedProblem n m) where
  mem problem x := x ∈ problem.feasibleSet

/-- Membership in `problem.feasibleSet` is exactly the equality constraint system `Aᵀ x = b`. -/
theorem mem_feasibleSet_iff
    (problem : LinearEqualityConstrainedProblem n m) (x : Point) :
    x ∈ problem.feasibleSet ↔
      problem.constraintMatrixᵀ *ᵥ x = problem.constraintTarget :=
  mem_linearlyConstrainedFeasibleSet_iff _ _ _

end LinearEqualityConstrainedProblem
