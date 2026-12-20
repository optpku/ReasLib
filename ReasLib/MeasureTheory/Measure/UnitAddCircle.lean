/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Normalized volume on the additive circle of period one. -/

public section

open MeasureTheory

/-- Volume on the additive circle of period one has total mass one. -/
instance UnitAddCircle.instIsProbabilityMeasureVolume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩
