module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

public section

namespace Real

/-- If `f : ℝ → ℝ` has derivative `f' x` at every real point `x`, then `f'` is measurable
from the real Borel σ-algebra to itself. -/
theorem measurable_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    Measurable f' := by
  -- Derivative uniqueness identifies `f'` with the measurable function `deriv f`.
  simpa only [deriv_eq hderiv] using (measurable_deriv f)

end Real
