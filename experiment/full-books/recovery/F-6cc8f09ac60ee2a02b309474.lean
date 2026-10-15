import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_13
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6cc8f09ac60ee2a02b309474



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open WithLp
open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (a : E) (b : ℝ)

/-  Definition 1.13: the half-space with normal vector `a` and offset `b`. -/

noncomputable def recovered_0 : Set E :=
  (innerSL ℝ a) ⁻¹' Set.Iic b

/- Definition 1.13: the textbook half-space with normal vector `a` and offset `b` is the
sublevel set of the canonical continuous linear functional `innerSL ℝ a`. -/
#check (halfSpace a b : Set E)

-- Proof sketch: unfold membership in `halfSpace a b`.
/-  A point lies in `halfSpace a b` exactly when its inner product with `a` is at most `b`. -/

example : @recovered_0 = @_root_.halfSpace := rfl
#print axioms recovered_0

theorem recovered_1 {a x : E} {b : ℝ} :
    x ∈ halfSpace a b ↔ ⟪a, x⟫ ≤ b := by
  first
  | exact _root_.mem_halfSpace_iff
  | solve | apply _root_.mem_halfSpace_iff <;> assumption

#print axioms recovered_1
section

variable {ι : Type*} [Fintype ι]

/-  The Chapter 1 half-space owner transported to the coordinate model `ι → ℝ` through the
canonical `L²` equivalence `toLp 2`. -/

noncomputable def recovered_2 (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' halfSpace (toLp 2 a) b

-- Proof sketch: membership in the pulled-back half-space means
-- `⟪toLp 2 a, toLp 2 x⟫ ≤ b`; the standard `toLp` inner-product bridge rewrites this as the
-- coordinate inequality `dotProduct a x ≤ b`.
/-  A coordinate vector `x` lies in `coordinateHalfSpace a b` exactly when
`dotProduct a x ≤ b`. -/

example : @recovered_2 = @_root_.coordinateHalfSpace := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHalfSpace a b ↔ dotProduct a x ≤ b := by
  first
  | exact _root_.mem_coordinateHalfSpace_iff
  | solve | apply _root_.mem_coordinateHalfSpace_iff <;> assumption

#print axioms recovered_3
end

end



end Recovery_F_6cc8f09ac60ee2a02b309474
