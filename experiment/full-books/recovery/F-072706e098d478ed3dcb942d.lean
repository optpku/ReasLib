import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_12
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_072706e098d478ed3dcb942d



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 1.12: the closed line segment between two points in a real vector space is the
canonical mathlib set `segment ℝ x y`; the companion declarations below record the textbook
one-parameter formulas for the closed and open line segments. -/
#check (segment ℝ)

-- Proof sketch: use `segment_eq_image`; then unpack membership in the image of `Icc (0 : ℝ) 1`
-- and rewrite the affine combination to match the textbook coefficient convention.
/-  Companion characterization of membership in the closed line segment `segment ℝ x y` by the
textbook one-parameter formula. -/

theorem recovered_0 {x y z : E} :
    z ∈ segment ℝ x y ↔
      ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  first
  | exact _root_.mem_segment_iff_exists_real
  | solve | apply _root_.mem_segment_iff_exists_real <;> assumption

#print axioms recovered_0

def recovered_1 (x y : E) : Set E :=
  openSegment ℝ x y \ {x}

-- Proof sketch: unfold `openLineSegment`; when `x ≠ y`, mathlib already knows that `x` is not in
-- `openSegment ℝ x y`, so removing `{x}` does nothing.
/-  When the endpoints are distinct, the textbook open line segment agrees with mathlib's
`openSegment`. -/

example : @recovered_1 = @_root_.openLineSegment := rfl
#print axioms recovered_1

theorem recovered_2 {x y : E} (hxy : x ≠ y) :
    openLineSegment x y = openSegment ℝ x y := by
  first
  | exact _root_.openLineSegment_eq_openSegment
  | solve | apply _root_.openLineSegment_eq_openSegment <;> assumption

#print axioms recovered_2

theorem recovered_3 {x y z : E} (hxy : x ≠ y) :
    z ∈ openLineSegment x y ↔
      ∃ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  first
  | exact _root_.mem_openLineSegment_iff
  | solve | apply _root_.mem_openLineSegment_iff <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : E) :
    openLineSegment x x = (∅ : Set E) := by
  first
  | exact _root_.openLineSegment_self
  | solve | apply _root_.openLineSegment_self <;> assumption

#print axioms recovered_4
end



end Recovery_F_072706e098d478ed3dcb942d
