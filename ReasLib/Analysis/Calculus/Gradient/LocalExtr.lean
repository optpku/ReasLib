module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Basic

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The gradient of a real-valued function on a real Hilbert space vanishes at a local
minimizer. This holds for the totalized gradient without a differentiability hypothesis. -/
theorem IsLocalMin.gradient_eq_zero (J : H → ℝ) {fStar : H}
    (hmin : IsLocalMin J fStar) :
    gradient J fStar = 0 := by
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [toDual_gradient, hmin.fderiv_eq_zero, map_zero]

/-- At a feasible local minimizer `fStar` of a real-valued function `J` on a convex set
`C` in a real Hilbert space, the gradient has nonnegative inner product with every feasible
displacement `f - fStar` with `f ∈ C`, provided `J` is Fréchet differentiable at `fStar`. -/
theorem IsLocalMinOn.inner_gradient_sub_nonneg (J : H → ℝ) {C : Set H} {fStar f : H}
    (hC_convex : Convex ℝ C) (hfStar : fStar ∈ C)
    (hmin : IsLocalMinOn J C fStar) (hJ : DifferentiableAt ℝ J fStar) (hf : f ∈ C) :
    0 ≤ inner ℝ (gradient J fStar) (f - fStar) := by
  have h_tangent : f - fStar ∈ posTangentConeAt C fStar :=
    sub_mem_posTangentConeAt_of_segment_subset (hC_convex.segment_subset hfStar hf)
  have h_nonneg : 0 ≤ (fderiv ℝ J fStar) (f - fStar) :=
    hmin.hasFDerivWithinAt_nonneg hJ.hasFDerivAt.hasFDerivWithinAt h_tangent
  rw [hJ.hasGradientAt.fderiv_apply] at h_nonneg
  exact h_nonneg
