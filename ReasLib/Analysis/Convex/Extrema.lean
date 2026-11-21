module

public import Mathlib.Analysis.Convex.Extrema

public section

/-- A feasible local minimizer of a strictly convex real-valued function on a subset of a
topological real module has strictly smaller value than every other feasible point. -/
theorem StrictConvexOn.lt_of_isLocalMinOn
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} {f : E → ℝ} {xStar x : E}
    (hxStar : xStar ∈ S) (hf : StrictConvexOn ℝ S f) (hmin : IsLocalMinOn f S xStar)
    (hx : x ∈ S) (hxx : x ≠ xStar) :
    f xStar < f x := by
  have hminStar : IsMinOn f S xStar :=
    IsMinOn.of_isLocalMinOn_of_convexOn hxStar hmin hf.convexOn
  by_contra hlt
  have hle : f x ≤ f xStar := le_of_not_gt hlt
  have hminX : IsMinOn f S x := fun y hy ↦ le_trans hle (hminStar hy)
  exact hxx (hf.eq_of_isMinOn hminStar hminX hxStar hx).symm
