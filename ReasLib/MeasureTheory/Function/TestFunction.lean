/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurable test functions

This module bundles two classes of tests on a measurable space. Nonnegative tests take
values in the extended nonnegative reals, and bounded real tests carry a uniform bound
on their absolute values. Both types coerce to functions and provide measurability of
the underlying map.
-/

@[expose] public section

open scoped ENNReal

universe v

/-- A nonnegative measurable test function on `E`, taking values in `ℝ≥0∞`. -/
abbrev NonnegativeMeasurableFunction (E : Type v) [MeasurableSpace E] :=
  {f : E → ℝ≥0∞ // Measurable f}

namespace NonnegativeMeasurableFunction

variable {E : Type v} [MeasurableSpace E]

/-- The underlying nonnegative measurable function. -/
abbrev toFun (f : NonnegativeMeasurableFunction E) : E → ℝ≥0∞ := f.val

/-- The underlying nonnegative function is measurable. -/
theorem measurable_toFun (f : NonnegativeMeasurableFunction E) : Measurable f.toFun :=
  f.property

/-- Evaluate a nonnegative measurable test by applying its underlying function. -/
instance instCoeFun : CoeFun (NonnegativeMeasurableFunction E) (fun _ ↦ E → ℝ≥0∞) where
  coe f := f.toFun

end NonnegativeMeasurableFunction

/-- A measurable real-valued test function on `E` whose absolute value has a uniform bound. -/
abbrev RealValuedBoundedMeasurableFunction (E : Type v) [MeasurableSpace E] :=
  {f : E → ℝ // Measurable f ∧ (∃ C : ℝ, ∀ x, |f x| ≤ C)}

namespace RealValuedBoundedMeasurableFunction

variable {E : Type v} [MeasurableSpace E]

/-- The underlying bounded measurable real-valued function. -/
abbrev toFun (f : RealValuedBoundedMeasurableFunction E) : E → ℝ := f.val

/-- The underlying bounded real-valued function is measurable. -/
theorem measurable_toFun (f : RealValuedBoundedMeasurableFunction E) : Measurable f.toFun :=
  f.property.1

/-- The absolute value of the underlying real-valued function has a uniform bound. -/
theorem bound' (f : RealValuedBoundedMeasurableFunction E) : ∃ C : ℝ, ∀ x, |f.toFun x| ≤ C :=
  f.property.2

/-- Evaluate a bounded measurable real test by applying its underlying function. -/
instance instCoeFun : CoeFun (RealValuedBoundedMeasurableFunction E) (fun _ ↦ E → ℝ) where
  coe f := f.toFun

end RealValuedBoundedMeasurableFunction
