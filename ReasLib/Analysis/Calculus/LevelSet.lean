module

public import Mathlib

@[expose] public section
namespace ReasLib

/-- The zero level set of a scalar function `g : Fin n → ℝ → ℝ`, viewed as a hypersurface. -/
def hypersurfaceDefinedBy (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | g x = 0}

end ReasLib
