module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped Gradient

noncomputable section

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A local minimizer of a real-valued function on a complete real inner-product space has
vanishing totalized gradient. -/
theorem IsLocalMin.gradient_eq_zero
    {f : E → ℝ} {xStar : E} (hmin : IsLocalMin f xStar) :
    ∇ f xStar = 0 := by
  by_cases hf : DifferentiableAt ℝ f xStar
  · have hstationary : HasGradientAt f 0 xStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa [IsLocalMin.fderiv_eq_zero hmin] using hf.hasFDerivAt
    exact hstationary.gradient
  · simpa using gradient_eq_zero_of_not_differentiableAt hf

/-- A differentiable local minimizer carries the canonical zero-gradient witness. -/
theorem IsLocalMin.hasGradientAt_zero_of_differentiableAt
    {f : E → ℝ} {xStar : E} (hmin : IsLocalMin f xStar) (hf : DifferentiableAt ℝ f xStar) :
    HasGradientAt f 0 xStar := by
  convert hf.hasGradientAt using 1
  exact (hmin.gradient_eq_zero).symm

/-- A global minimizer on `Set.univ` has vanishing totalized gradient. -/
theorem IsMinOn.gradient_eq_zero
    {f : E → ℝ} {xStar : E} (hmin : IsMinOn f Set.univ xStar) :
    ∇ f xStar = 0 := by
  exact (hmin.isLocalMin (by simp)).gradient_eq_zero

/-- A differentiable global minimizer on `Set.univ` carries the canonical zero-gradient witness. -/
theorem IsMinOn.hasGradientAt_zero_of_differentiableAt
    {f : E → ℝ} {xStar : E} (hf : DifferentiableAt ℝ f xStar)
    (hmin : IsMinOn f Set.univ xStar) :
    HasGradientAt f 0 xStar := by
  convert hf.hasGradientAt using 1
  exact (hmin.gradient_eq_zero).symm

end
