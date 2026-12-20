/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integration against stochastic matrix rows

On a countable discrete state space, a real function with summable absolute
values weighted by a stochastic matrix row is integrable against the
corresponding kernel measure. Its integral is the sum of the function values
weighted by that row.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Absolute summability of a real function weighted by a stochastic row implies integrability
against the corresponding row measure. -/
theorem integrable_discreteMatrixKernel_of_summable_norm
    {p : E → E → ℝ≥0∞} [Countable E]
    (hp : IsStochasticMatrix p) (f : E → ℝ) (x : E)
    (hpf : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖)) :
    Integrable f (discreteMatrixKernel p x) := by
  rw [discreteMatrixKernel_apply]
  exact integrable_sum_dirac (hp.entry_ne_top x) hpf

/-- The integral of a real function against a stochastic row measure is its weighted series
when the row action is absolutely summable. -/
theorem integral_discreteMatrixKernel_eq_tsum_of_summable_norm
    {p : E → E → ℝ≥0∞} [Countable E]
    (hp : IsStochasticMatrix p) (f : E → ℝ) (x : E)
    (hpf : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖)) :
    ∫ y, f y ∂discreteMatrixKernel p x = ∑' y : E, (p x y).toReal * f y := by
  rw [discreteMatrixKernel_apply]
  simpa only [smul_eq_mul] using integral_sum_dirac_eq_tsum (hp.entry_ne_top x) hpf

end ProbabilityTheory
