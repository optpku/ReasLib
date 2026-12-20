/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Integrability on compact and bounded sets -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem ContinuousOn.memLp_restrict_compact {S : Set X} (hS : IsCompact S)
    {f : X → F} (hf : ContinuousOn f S) (p : ℝ≥0∞) : MemLp f p (μ.restrict S) := by
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hS hS.measurableSet) C
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact hC x hx


theorem _root_.Continuous.memLp_of_isBounded {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {f : Y → F} (hf : Continuous f) {s : Set Y} (hs : Bornology.IsBounded s) (p : ℝ≥0∞) :
    MemLp f p (ν.restrict s) :=
  (hf.continuousOn.memLp_restrict_compact hs.isCompact_closure p).mono_measure
    (Measure.restrict_mono_set ν subset_closure)

end MeasureTheory
