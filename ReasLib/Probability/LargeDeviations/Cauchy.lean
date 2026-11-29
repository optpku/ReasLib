module

public import ReasLib.Probability.Distributions.Cauchy.MGF
public import ReasLib.Probability.LargeDeviations.CgfRate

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
