module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Affine hyperplanes in real inner product spaces

The affine hyperplane determined by a normal vector and an offset, expressed as the
level set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane with normal vector `a` and offset `b`, the set of points `x` in a
real inner product space whose inner product with `a` equals `b`. -/
public noncomputable def hyperplane (a : E) (b : ℝ) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set ℝ)).comap (((innerSL ℝ a).toLinearMap).toAffineMap)

/-- A point lies in the affine hyperplane `hyperplane a b` exactly when its inner product
with the normal vector `a` equals the offset `b`. -/
@[simp] public theorem mem_hyperplane_iff (a : E) (b : ℝ) (x : E) :
    x ∈ hyperplane a b ↔ ⟪a, x⟫ = b := by
  rw [hyperplane, AffineSubspace.mem_comap]
  simp
