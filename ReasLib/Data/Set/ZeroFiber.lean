module

public import Mathlib.Data.Set.Operations

@[expose] public section

universe u v

namespace SmoothNonlinearEquationProblem

variable {E₁ : Type u} {E₂ : Type v}
variable [Zero E₂]

/-- The exact solution set of `problem` is its zero fiber, the preimage of `{0}`. -/
def solutionSet (problem : E₁ → E₂) : Set E₁ :=
  problem ⁻¹' ({0} : Set E₂)

/-- A point lies in the zero fiber of `problem` exactly when `problem` vanishes there. -/
@[simp]
theorem mem_solutionSet_iff
    (problem : E₁ → E₂) (x : E₁) :
    x ∈ solutionSet problem ↔ problem x = 0 :=
  Iff.rfl

end SmoothNonlinearEquationProblem
