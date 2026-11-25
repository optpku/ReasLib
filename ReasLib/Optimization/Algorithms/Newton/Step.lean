module

public import ReasLib.Analysis.Calculus.Gradient.Hessian

public section

noncomputable section

namespace Newton

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, `IsStep J f s` records the Newton normal equation
`gradient J f + hessian J f s = 0` for the proposed displacement `s` at the base point `f`. -/
@[expose] def IsStep (J : H → ℝ) (f s : H) : Prop :=
  gradient J f + hessian J f s = 0

/-- A displacement `s` is a Newton step for `J` at `f` if and only if the gradient at `f`
plus the Hessian at `f` applied to `s` vanishes. -/
theorem isStep_iff (J : H → ℝ) (f s : H) :
    IsStep J f s ↔ gradient J f + hessian J f s = 0 := by
  -- `IsStep` is defined by the Newton normal equation.
  rfl

end Newton
