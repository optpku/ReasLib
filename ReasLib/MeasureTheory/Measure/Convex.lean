module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public section

open scoped NNReal

namespace MeasureTheory

/-- On any measurable space, the set of probability measures is convex under
nonnegative real weights. A combination `a • μ + b • ν` has total mass one
when both measures have total mass one and `a + b = 1`. -/
theorem convex_setOf_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] :
    Convex ℝ≥0 {μ : Measure Ω | IsProbabilityMeasure μ} := by
  rw [convex_iff_add_mem]
  intro μ hμ ν hν a b _ _ hab
  have hμ_univ : μ Set.univ = 1 := isProbabilityMeasure_iff.mp hμ
  have hν_univ : ν Set.univ = 1 := isProbabilityMeasure_iff.mp hν
  apply isProbabilityMeasure_iff.mpr
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hμ_univ, hν_univ,
    ENNReal.smul_one, ENNReal.smul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]

end MeasureTheory
