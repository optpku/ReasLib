module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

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
