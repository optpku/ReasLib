/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Monotone
public import ReasLib.MeasureTheory.Measure.RadonNikodym

/-!
# Derivatives on Stieltjes-null sets

A real Stieltjes function has derivative zero Lebesgue-almost everywhere
on any set of zero mass for its Stieltjes measure. The result uses the
almost-everywhere identification of the ordinary derivative with the
Radon–Nikodym derivative with respect to Lebesgue measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

public section

open MeasureTheory Set Filter
open scoped Pointwise Topology

/-- If `F` is the distribution function of a Stieltjes measure and `A` is
`F.measure`-null, then `F` has derivative `0` Lebesgue-almost everywhere on `A`. -/
theorem StieltjesFunction.ae_hasDerivAt_zero_of_measure_zero
    (F : StieltjesFunction ℝ) {A : Set ℝ} (hA_null : F.measure A = 0) :
    ∀ᵐ x ∂(volume.restrict A), HasDerivAt F 0 x := by
  have hrestrict : volume.restrict A ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hDeriv : ∀ᵐ x ∂(volume.restrict A), HasDerivAt F (F.measure.rnDeriv volume x).toReal x :=
    hrestrict.ae_le F.ae_hasDerivAt
  filter_upwards [hDeriv,
    MeasureTheory.Measure.rnDeriv_ae_eq_zero_restrict_of_measure_zero (μ := F.measure) (ν := volume) (A := A) hA_null]
    with x hx hzero
  -- Rewrite the derivative supplied by the owner theorem using the null-set Radon-Nikodym value.
  change F.measure.rnDeriv volume x = 0 at hzero
  simpa [hzero] using hx
