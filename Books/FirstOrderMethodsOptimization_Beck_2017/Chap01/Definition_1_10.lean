module

public import ReasLib.Analysis.InnerProductSpace.Hyperplane

@[expose] public section

universe u

open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Definition 1.10: for a normal vector `a` and offset `b`, the hyperplane with normal vector `a`
and offset `b` is the affine subspace of points whose inner product with `a` is `b`. -/
#check (hyperplane : E → ℝ → AffineSubspace ℝ E)

/- Definition 1.10: a point `x` lies in `hyperplane a b` exactly when its inner product with `a`
is `b`. -/
#check (mem_hyperplane_iff : ∀ (a : E) (b : ℝ) (x : E), x ∈ hyperplane a b ↔ ⟪a, x⟫ = b)

section

variable {ι : Type*} [Fintype ι]

/- Definition 1.10: the coordinate hyperplane is the pullback of an affine hyperplane
along the canonical `L²` equivalence. -/
#check (coordinateHyperplane : (ι → ℝ) → ℝ → Set (ι → ℝ))

/- Definition 1.10: a coordinate vector lies in the coordinate hyperplane exactly when
its dot product with the normal vector equals the offset. -/
#check (mem_coordinateHyperplane_iff : ∀ (a x : ι → ℝ) (b : ℝ),
  x ∈ coordinateHyperplane a b ↔ dotProduct a x = b)

end

end
