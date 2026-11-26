module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

open scoped Pointwise

universe u

namespace Set

variable {E : Type u} [Add E]

/-- The translation recession cone of `C` consists of the vectors `x` whose left translates
`{x} + C` are contained in `C`. -/
def translationRecessionCone (C : Set E) : Set E :=
  {x : E | ({x} : Set E) + C ⊆ C}

/-- Membership in the translation recession cone means that translating `C` on the left by
`x` keeps it inside `C`. -/
theorem mem_translationRecessionCone_iff {C : Set E} {x : E} :
    x ∈ translationRecessionCone C ↔ ({x} : Set E) + C ⊆ C := by
  rfl

end Set
