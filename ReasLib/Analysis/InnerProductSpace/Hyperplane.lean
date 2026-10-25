/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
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

section

open WithLp

variable {ι : Type*} [Fintype ι]

/-- The pullback of an affine hyperplane to the coordinate space `ι → ℝ` along the
canonical `L²` equivalence `toLp 2`. -/
public noncomputable def coordinateHyperplane (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι))

/-- A coordinate vector `x` lies in `coordinateHyperplane a b` exactly when
`dotProduct a x = b`. -/
@[simp] public theorem mem_coordinateHyperplane_iff (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHyperplane a b ↔ dotProduct a x = b := by
  change toLp 2 x ∈ hyperplane (toLp 2 a) b ↔ dotProduct a x = b
  rw [mem_hyperplane_iff]
  rw [show inner ℝ (toLp 2 a) (toLp 2 x) = dotProduct a x by
    simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp a x)]

end
