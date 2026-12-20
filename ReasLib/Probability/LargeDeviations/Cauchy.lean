/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Cauchy.MGF
public import ReasLib.Probability.LargeDeviations.CgfRate

/-!
# The cumulant conjugate of a Cauchy law

For a Cauchy law with positive scale, the exponential moment is finite only
at tilt zero. Consequently the Fenchel conjugate of the extended cumulant
generating function is identically zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open scoped ProbabilityTheory

namespace ProbabilityTheory

-- Every nonzero tilt contributes `⊥` to the supremum, while the zero tilt contributes `0`.
/-- The Fenchel conjugate of the extended logarithmic moment-generating function of a
nondegenerate Cauchy law is zero at every real argument. -/
theorem conjugate_extendedCgf_cauchyMeasure_eq_zero
    (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) (x : ℝ) :
    conjugate_function_primal (Λ(id; cauchyMeasure x₀ γ)) x = 0 := by
  exact conjugate_extendedCgf_eq_zero_of_domain_eq_singleton
    (cauchyMeasure x₀ γ) id (integrableExpSet_id_cauchyMeasure x₀ hγ) x

end ProbabilityTheory
