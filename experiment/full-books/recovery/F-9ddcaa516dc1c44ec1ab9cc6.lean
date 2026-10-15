import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_10
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9ddcaa516dc1c44ec1ab9cc6



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open WithLp
open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Definition 1.10: for a nonzero normal vector `a`, the hyperplane with normal vector `a` and
offset `b` is the affine subspace of points whose inner product with `a` is `b`. The defining
formula is canonical and extends to arbitrary `a`. -/

noncomputable def recovered_0 (a : E) (b : ℝ) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set ℝ)).comap (((innerSL ℝ a).toLinearMap).toAffineMap)

-- Proof sketch: unfold `hyperplane`; membership in the defining set is exactly the displayed
-- inner-product equation.
/-  A point `x` lies in `hyperplane a b` exactly when its inner product with `a` is `b`. -/

example : @recovered_0 = @_root_.hyperplane := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (a : E) (b : ℝ) (x : E) :
    x ∈ hyperplane a b ↔ ⟪a, x⟫ = b := by
  first
  | exact _root_.mem_hyperplane_iff
  | solve | apply _root_.mem_hyperplane_iff <;> assumption

#print axioms recovered_1
section

variable {ι : Type*} [Fintype ι]

/-  The Chapter 1 hyperplane owner transported to the coordinate model `ι → ℝ` through the
canonical `L²` equivalence `toLp 2`. -/

noncomputable def recovered_2 (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι))

-- Proof sketch: membership in the pulled-back hyperplane is membership in the Euclidean
-- hyperplane, which is the inner-product equation `⟪toLp 2 a, toLp 2 x⟫ = b`; the standard
-- `toLp` inner-product bridge identifies that equation with `dotProduct a x = b`.
/-  A coordinate vector `x` lies in `coordinateHyperplane a b` exactly when
`dotProduct a x = b`. -/

example : @recovered_2 = @_root_.coordinateHyperplane := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHyperplane a b ↔ dotProduct a x = b := by
  first
  | exact _root_.mem_coordinateHyperplane_iff
  | solve | apply _root_.mem_coordinateHyperplane_iff <;> assumption

#print axioms recovered_3
end

end



end Recovery_F_9ddcaa516dc1c44ec1ab9cc6
