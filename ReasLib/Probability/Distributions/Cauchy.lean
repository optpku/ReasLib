module

public import Mathlib.Probability.Distributions.Cauchy

public section

open MeasureTheory

namespace ProbabilityTheory

/-- For a positive real scale `a`, the centered Cauchy measure is volume weighted by
the Cauchy density with center zero and scale `Real.toNNReal a`. -/
theorem cauchyMeasure_eq_withDensity_of_pos {a : ℝ} (ha : 0 < a) :
    cauchyMeasure 0 (Real.toNNReal a) = volume.withDensity (cauchyPDF 0 (Real.toNNReal a)) :=
  cauchyMeasure_of_scale_ne_zero 0 (ne_of_gt (Real.toNNReal_pos.mpr ha))

/-- For a positive real scale `a`, the centered Cauchy measure with scale
`Real.toNNReal a` is a probability measure. -/
theorem cauchyMeasure_isProbabilityMeasure_of_pos {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (cauchyMeasure 0 (Real.toNNReal a)) :=
  inferInstance

end ProbabilityTheory
