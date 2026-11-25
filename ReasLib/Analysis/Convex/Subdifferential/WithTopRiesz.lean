module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import Mathlib.Analysis.InnerProductSpace.Dual

public section

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Under the Riesz identification in a complete real inner-product space, the dual
affine-support inequality at `x` is equivalent to the subgradient condition for the
pointwise lift of `f` to `WithTop ℝ`. -/
theorem dualAffineSupport_iff_isSubgradientAt
    {f : E → ℝ} {x : E} {g : StrongDual ℝ E} :
    (∀ y : E, f x + (g y - g x) ≤ f y) ↔
      IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x ((InnerProductSpace.toDual ℝ E).symm g) := by
  rw [IsSubgradientAt.coe_real_iff]
  simp only [InnerProductSpace.toDual_symm_apply, map_sub]

/-- The inverse Riesz image of `g` belongs to the subdifferential of the pointwise lift of
`f` to `WithTop ℝ` at `x` exactly when `g` gives a dual affine support at `x`. -/
@[simp] theorem toDual_symm_mem_subdifferential_iff
    {f : E → ℝ} {x : E} {g : StrongDual ℝ E} :
    (InnerProductSpace.toDual ℝ E).symm g ∈ ∂ (fun y ↦ (f y : WithTop ℝ))(x) ↔
      ∀ y : E, f x + (g y - g x) ≤ f y := by
  rw [mem_subdifferential_iff]
  exact dualAffineSupport_iff_isSubgradientAt.symm

/-- At the origin, the inverse Riesz image of `g` belongs to the subdifferential of the
pointwise lift of `f` to `WithTop ℝ` exactly when `f 0 + g y ≤ f y` for every `y`. -/
@[simp] theorem toDual_symm_mem_subdifferential_zero_iff
    {f : E → ℝ} {g : StrongDual ℝ E} :
    (InnerProductSpace.toDual ℝ E).symm g ∈ ∂ (fun y ↦ (f y : WithTop ℝ))((0 : E)) ↔
      ∀ y : E, f 0 + g y ≤ f y := by
  simpa only [map_zero, sub_zero] using
    (toDual_symm_mem_subdifferential_iff (f := f) (x := 0) (g := g))
