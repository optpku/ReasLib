/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of a real derivative

A function that gives the derivative of a real function at every point is
Borel measurable. Uniqueness identifies the prescribed derivative with
`deriv f`, whose measurability is available in Mathlib.
-/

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
