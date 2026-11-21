module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap

public section

open scoped RealInnerProductSpace

universe u

/-- A real-valued affine map on a real module is convex on every convex subset of its domain.
It is the affine precomposition of the identity on the real line, restricted to the given set. -/
theorem AffineMap.convexOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {s : Set E} (hs : Convex ℝ s) :
    ConvexOn ℝ s (f : E → ℝ) := by
  have hid : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x) := convexOn_id convex_univ
  have hf := (hid.comp_affineMap f).subset (by simp) hs
  exact hf.congr (fun _ _ ↦ rfl)

/-- For a fixed vector `a` in a real inner product space and an offset `alpha : ℝ`, the function
`x ↦ alpha + ⟪a, x⟫` is convex on every convex set. The constant offset and the linear
functional `innerSL ℝ a` together give a real-valued affine map. -/
theorem convexOn_const_add_inner {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set E) (hs : Convex ℝ s) (alpha : ℝ) (a : E) :
    ConvexOn ℝ s (fun x ↦ alpha + ⟪a, x⟫) := by
  let f : E →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ E alpha + ((innerSL ℝ a).toLinearMap).toAffineMap
  refine (f.convexOn hs).congr ?_
  intro x _
  change alpha + innerSL ℝ a x = alpha + ⟪a, x⟫
  rw [innerSL_apply_apply]
