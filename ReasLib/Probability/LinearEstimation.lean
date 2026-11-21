module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

noncomputable section

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} {n : Type v} {m : Type w} [Fintype m] [DecidableEq m]

/-- The estimator obtained by applying the coefficient matrix `B` to the observed random vector
`Z`. -/
@[expose]
def linearEstimator (B : Matrix n m ℝ) (Z : Ω → EuclideanSpace ℝ m) :
    Ω → EuclideanSpace ℝ n :=
  fun ω ↦ B.toEuclideanLin (Z ω)

/-- At `ω`, the linear estimator is the action of the coefficient matrix `B` on `Z ω`. -/
theorem linearEstimator_apply (B : Matrix n m ℝ) (Z : Ω → EuclideanSpace ℝ m) (ω : Ω) :
    linearEstimator B Z ω = B.toEuclideanLin (Z ω) := rfl

end ProbabilityTheory
