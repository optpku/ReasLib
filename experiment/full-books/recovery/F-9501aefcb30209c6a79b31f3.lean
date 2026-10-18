import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_32
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9501aefcb30209c6a79b31f3





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp

section

variable {ι : Type*} [Fintype ι]

local notation "E" => ι → ℝ

/-
Example 6.32 is `bridge/view` in the Chapter 6 projection domain. The core owners are the
set-valued projection map `P[...]`, the box owner `Box[ℓ,u]`, and the Chapter 1 canonical
half-space/hyperplane owners on the canonical Euclidean space `EuclideanSpace ℝ ι`,
transported back to coordinates through the bridge owners `coordinateHalfSpace` and
`coordinateHyperplane`. The scalar formulas `aᵀ y ≤ b` and `aᵀ y = b` are derived coordinate
views, so the target statements should use those owner sets directly rather than raw pullback
syntax.
-/

-- Proof sketch: if the box projection set already lies in the coordinate half-space
-- `coordinateHalfSpace a b`,
-- then all box minimizers are feasible for the smaller problem, and no point in the intersection
-- can improve the distance beyond the box minimum.
/-  Example 6.32, feasible branch: if the box projection `P[Box[ℓ,u]] x` already lies in the
coordinate closed half-space `coordinateHalfSpace a b`, then projecting onto the intersection with
the box does not change the projected set. This is the finite-index owner-level form, matching
the Chapter 1 half-space owner and the Chapter 6 box owner directly rather than a
numbered-coordinate model. -/

theorem recovered_0
    (a : E) (b : ℝ) (l u : ι → EReal)
    (x : E)
    (hfeas : P[Box[l,u]] x ⊆ coordinateHalfSpace a b) :
    P[(coordinateHalfSpace a b ∩ Box[l,u])] x =
      P[Box[l,u]] x := by
  first
  | exact _root_.projection_mapping_halfSpace_inter_box_eq_box
  | exact _root_.projection_mapping_halfSpace_inter_box_eq_box (a := a) (b := b) (l := l) (u := u) (x := x) (hfeas := hfeas)
  | solve | apply _root_.projection_mapping_halfSpace_inter_box_eq_box <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_9501aefcb30209c6a79b31f3
