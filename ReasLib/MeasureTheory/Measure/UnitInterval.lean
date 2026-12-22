/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Source: https://github.com/openai/math
-/
/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Detector/CylinderMeasure.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue probability measure on the closed real unit interval

We keep the sample space equal to the real line. This lets the same
measure describe an interval in a Fourier integral, one period of a
cylinder, and the sample points of a real-valued process.
-/

@[expose] public section

namespace MeasureTheory

/-- Lebesgue measure restricted to the closed unit interval. -/
noncomputable def volumeUnitInterval : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_volumeUnitInterval : IsProbabilityMeasure volumeUnitInterval := by
  constructor
  simp [volumeUnitInterval, Real.volume_Icc]

end MeasureTheory
