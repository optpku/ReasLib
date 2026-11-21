module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Half-spaces in real inner product spaces

The closed half-space determined by a normal vector and an offset, expressed as the
sublevel set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed half-space with normal vector `a` and offset `b`, the set of points `x`
such that `⟪a, x⟫ ≤ b`. -/
public noncomputable def halfSpace (a : E) (b : ℝ) : Set E :=
  (innerSL ℝ a) ⁻¹' Set.Iic b

/-- A point lies in the closed half-space `halfSpace a b` exactly when its inner product
with the normal vector `a` is at most the offset `b`. -/
public theorem mem_halfSpace_iff {a x : E} {b : ℝ} :
    x ∈ halfSpace a b ↔ ⟪a, x⟫ ≤ b := by
  simp [halfSpace]

/-- The inner-product sublevel half-space is convex: its defining inequality is preserved
under convex combinations. -/
public lemma convex_halfSpace_owner (a : E) (α : ℝ) : Convex ℝ (halfSpace a α) := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  rw [mem_halfSpace_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    t₁ * inner ℝ a x + t₂ * inner ℝ a y ≤ t₁ * α + t₂ * α := by
      gcongr
    _ = (t₁ + t₂) * α := by
      ring
    _ = α := by
      rw [hsum, one_mul]

@[expose] public section

open WithLp

variable {ι : Type*} [Fintype ι]

/-- The pullback of a closed half-space to the coordinate space `ι → ℝ` along the
canonical `L²` equivalence `WithLp.toLp 2`. -/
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
