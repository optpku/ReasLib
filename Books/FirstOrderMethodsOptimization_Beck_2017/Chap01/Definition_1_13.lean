module

public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

universe u

open WithLp
open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Definition 1.13: the half-space with normal vector `a` and offset `b` is the sublevel
set `{x | ⟪a, x⟫ ≤ b}`. -/
#check (halfSpace : E → ℝ → Set E)

/- Definition 1.13: a point lies in the half-space `halfSpace a b` exactly when its inner
product with `a` is at most `b`. -/
#check (mem_halfSpace_iff : ∀ {a x : E} {b : ℝ}, x ∈ halfSpace a b ↔ ⟪a, x⟫ ≤ b)

section

variable {ι : Type*} [Fintype ι]

/-- The Chapter 1 half-space owner transported to the coordinate model `ι → ℝ` through the
canonical `L²` equivalence `toLp 2`. -/
noncomputable def coordinateHalfSpace (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' halfSpace (toLp 2 a) b

-- Proof sketch: membership in the pulled-back half-space means
-- `⟪toLp 2 a, toLp 2 x⟫ ≤ b`; the standard `toLp` inner-product bridge rewrites this as the
-- coordinate inequality `dotProduct a x ≤ b`.
/-- A coordinate vector `x` lies in `coordinateHalfSpace a b` exactly when
`dotProduct a x ≤ b`. -/
@[simp] theorem mem_coordinateHalfSpace_iff (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHalfSpace a b ↔ dotProduct a x ≤ b := by
  rw [coordinateHalfSpace, Set.mem_preimage, mem_halfSpace_iff]
  rw [show inner ℝ (toLp 2 a) (toLp 2 x) = dotProduct a x by
    simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp a x)]

end

end
