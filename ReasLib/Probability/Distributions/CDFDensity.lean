/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Densities of multivariate distribution functions

`IsDensityOfCDF F f` requires that `f` be integrable with respect to Lebesgue
measure and pointwise nonnegative on finite-dimensional real coordinate space.
It identifies `F x` with the integral of `f` over the closed lower orthant
ending at `x`. An instance makes integrability available as a `Fact`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- A function `f` on `Fin n → ℝ` is a density of the distribution function `F` if it is
integrable with respect to volume, nonnegative at every point, and for every `x`, the value
`F x` is the integral of `f` over the closed lower orthant `Set.Iic x`. -/
class IsDensityOfCDF {n : ℕ}
    (F : outParam ((Fin n → ℝ) → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop where
  integrable : Integrable f
  nonneg : ∀ x, 0 ≤ f x
  eq_integral_lowerClosedOrthant : ∀ x, F x = ∫ t in Set.Iic x, f t

/-- The density conditions for `F` and `f` give a `Fact` that `f` is integrable
with respect to volume. -/
instance instFactIntegrableOfIsDensityOfCDF {n : ℕ}
    {F f : (Fin n → ℝ) → ℝ} [h : IsDensityOfCDF F f] :
    Fact (Integrable f) :=
  ⟨h.integrable⟩

end ProbabilityTheory
