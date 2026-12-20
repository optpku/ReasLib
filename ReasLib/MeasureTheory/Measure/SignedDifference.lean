/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Signed differences of finite measures

`Measure.signedDiff` turns two finite measures on the same measurable space
into a signed measure by converting each to a signed measure and subtracting.
On a measurable set its value is the difference of the two real-valued masses.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
-/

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
