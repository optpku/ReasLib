module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Real.Basic

public section

namespace LineSearch

universe u

variable {X : Type u}

section

variable [Add X] [SMul ℝ X]

/-- The one-dimensional line-search profile `τ ↦ J (f_v + τ • p_v)`. -/
@[expose]
def profile (J : X → ℝ) (f_v p_v : X) : ℝ → ℝ :=
  fun τ ↦ J (f_v + τ • p_v)

/-- Evaluating `LineSearch.profile` recovers `J (f_v + τ • p_v)`. -/
theorem profile_apply (J : X → ℝ) (f_v p_v : X) (τ : ℝ) :
    profile J f_v p_v τ = J (f_v + τ • p_v) := rfl

end

/-- The line-search profile at zero equals the objective value at its base point. -/
theorem profile_zero [AddZeroClass X] [SMulWithZero ℝ X] (J : X → ℝ) (f_v p_v : X) :
    profile J f_v p_v 0 = J f_v := by
  rw [profile_apply, zero_smul, add_zero]

end LineSearch
