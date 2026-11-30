module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

public section

universe u

namespace ReasLib.Optimization.Optimality

variable {Q : Type u}

/-- If `xStar` globally minimizes the real-valued composite objective `f + Ψ` and `δ` bounds
the objective gap to `xStar` at every point, then at each `x` that gap is at most `δ x` and
is nonnegative. -/
theorem composite_gap_le_and_nonneg
    {f Ψ δ : Q → ℝ} {xStar x : Q}
    (hxStar : IsMinOn (f + Ψ) Set.univ xStar)
    (hdelta :
      ∀ y : Q, δ y ≥ (f y + Ψ y) - (f xStar + Ψ xStar)) :
    δ x ≥ (f x + Ψ x) - (f xStar + Ψ xStar) ∧
      0 ≤ (f x + Ψ x) - (f xStar + Ψ xStar) := by
  constructor
  · exact hdelta x
  · rw [isMinOn_univ_iff] at hxStar
    exact sub_nonneg.mpr (hxStar x)

end ReasLib.Optimization.Optimality
