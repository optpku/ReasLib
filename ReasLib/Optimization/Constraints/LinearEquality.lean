module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

public section

noncomputable section

open Matrix

variable {ambientDim constraintDim : ℕ}

/-- The feasible set of the equality-constrained system `Aᵀ x = b`. -/
@[expose] def linearlyConstrainedFeasibleSet
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (b : EuclideanSpace ℝ (Fin constraintDim)) : Set (EuclideanSpace ℝ (Fin ambientDim)) :=
  {x | Aᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp b}

/-- Membership in `linearlyConstrainedFeasibleSet A b` is exactly the equation `Aᵀ x = b`. -/
theorem mem_linearlyConstrainedFeasibleSet_iff
    (A : Matrix (Fin ambientDim) (Fin constraintDim) ℝ)
    (b : EuclideanSpace ℝ (Fin constraintDim)) (x : EuclideanSpace ℝ (Fin ambientDim)) :
    x ∈ linearlyConstrainedFeasibleSet A b ↔ Aᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp b :=
  Iff.rfl
