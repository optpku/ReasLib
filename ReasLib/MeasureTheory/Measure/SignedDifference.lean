module

public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Operations

public section

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The signed difference of two finite measures is obtained by converting each to a signed
measure and subtracting the second from the first. -/
@[expose] noncomputable def signedDiff (μpos μneg : Measure Ω) [IsFiniteMeasure μpos]
    [IsFiniteMeasure μneg] : SignedMeasure Ω :=
  μpos.toSignedMeasure - μneg.toSignedMeasure

/-- On a measurable set, the signed difference of two finite measures is the first measure's
real value minus the second measure's real value. -/
theorem signedDiff_apply (μpos μneg : Measure Ω) [IsFiniteMeasure μpos]
    [IsFiniteMeasure μneg] {s : Set Ω} (hs : MeasurableSet s) :
    μpos.signedDiff μneg s = μpos.real s - μneg.real s :=
  toSignedMeasure_sub_apply hs

end MeasureTheory.Measure
