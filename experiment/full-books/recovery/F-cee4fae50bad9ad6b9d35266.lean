import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_24
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cee4fae50bad9ad6b9d35266



-- Declarations for this item will be appended below by the statement pipeline.

section

variable {ι : Type*}

/- Definition 1.24 is `source-facing`: it introduces the coordinate box owner `Box[ℓ,u]` with
extended-real endpoints. The textbook box in `ℝ^n` with finite real bounds is the specialization
of this owner obtained by coercing the endpoints to `EReal`, and that specialization agrees with
the pointwise interval `Set.Icc`. -/

/-  The coordinate box in `ι → ℝ` with extended-real lower and upper bounds. -/

def recovered_0 (ℓ u : ι → EReal) : Set (ι → ℝ) :=
  {x | ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i}


-- Proof sketch: unfold `Box[ℓ,u]`; membership is definitionally the coordinatewise bound
-- condition.
/-  A point lies in `Box[ℓ,u]` exactly when each coordinate lies between the corresponding
extended-real lower and upper bounds. -/

example : @recovered_0 = @_root_.box := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {ℓ u : ι → EReal} {x : ι → ℝ} :
    x ∈ Box[ℓ,u] ↔ ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i := by
  first
  | exact _root_.mem_box_iff
  | solve | apply _root_.mem_box_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 (ℓ u : ι → EReal) : IsClosed (Box[ℓ,u] : Set (ι → ℝ)) := by
  first
  | exact _root_.isClosed_box
  | solve | apply _root_.isClosed_box <;> assumption

#print axioms recovered_2

theorem recovered_3 (ℓ u : ι → ℝ) :
    Box[(fun i ↦ (ℓ i : EReal)), fun i ↦ (u i : EReal)] = Set.Icc ℓ u := by
  first
  | exact _root_.box_eq_Icc
  | solve | apply _root_.box_eq_Icc <;> assumption

#print axioms recovered_3
end



end Recovery_F_cee4fae50bad9ad6b9d35266
