module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section

variable {n me mi : ℕ}

/-- A linearly constrained problem on `ℝ^n`, with equality constraints
`Aeqᵀ x = beq` and inequality constraints `bineq ≤ Aineqᵀ x`. -/
structure LinearTrustRegionProblem (n me mi : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  equalityMatrix : Matrix (Fin n) (Fin me) ℝ
  equalityRhs : EuclideanSpace ℝ (Fin me)
  inequalityMatrix : Matrix (Fin n) (Fin mi) ℝ
  inequalityRhs : EuclideanSpace ℝ (Fin mi)

/-- The equality-constraint values `Aeqᵀ x` of a linearly constrained problem. -/
def LinearTrustRegionProblem.equalityValues
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin me) :=
  let equalityMatrix := problem.equalityMatrix
  WithLp.toLp 2 (equalityMatrix.transpose.mulVec x.ofLp)

/-- The inequality-constraint values `Aineqᵀ x` of a linearly constrained problem. -/
def LinearTrustRegionProblem.inequalityValues
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin mi) :=
  let inequalityMatrix := problem.inequalityMatrix
  WithLp.toLp 2 (inequalityMatrix.transpose.mulVec x.ofLp)

/-- The feasible set of a linearly constrained problem consists of the points satisfying the
linear equalities exactly and the linear inequalities weakly. -/
def LinearTrustRegionProblem.feasibleSet
    (problem : LinearTrustRegionProblem n me mi) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x |
    problem.equalityValues x = problem.equalityRhs ∧
      ∀ i : Fin mi, problem.inequalityRhs i ≤ problem.inequalityValues x i}

namespace LinearTrustRegionProblem

/-- Unfolding `problem.feasibleSet` gives the coordinatewise equality and inequality
constraints. -/
theorem mem_feasibleSet_iff
    (problem : LinearTrustRegionProblem n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.feasibleSet ↔
      problem.equalityValues x = problem.equalityRhs ∧
        ∀ i : Fin mi, problem.inequalityRhs i ≤ problem.inequalityValues x i :=
  Iff.rfl

end LinearTrustRegionProblem

end
