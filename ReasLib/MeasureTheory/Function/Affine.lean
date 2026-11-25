module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public section

namespace MeasureTheory.ProbabilityMeasure

-- Proof sketch: affine maps on `ℝ` are continuous, hence measurable.
/-- Affine self-maps of `ℝ` are measurable. -/
theorem measurable_affineMap (a d : ℝ) : Measurable (fun x : ℝ ↦ a * x + d) := by
  exact (measurable_const (a := a) |>.mul measurable_id).add
    (measurable_const (a := d))

end MeasureTheory.ProbabilityMeasure
