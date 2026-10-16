import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cc66e96db8d8c9a44235b00e





-- Declarations for this item will be appended below by the statement pipeline.

universe u

open InnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 4.5 is `source-facing`. Its owner abstractions already exist upstream:
the indicator notation `δ_ C` / `extendedIndicator` in Chapter 2, the primal conjugate owner `f∗`
in Definition 4.1, and the
distance-based potential in Example 2.5 as `euclidean_distance_potential`. This file therefore
keeps the Fenchel-conjugacy identity specialized to that canonical project data, together with the
pointwise companion theorem used to rewrite the identity at a chosen `y`. The real-valued
distance potential is viewed as `EReal`-valued for conjugacy. -/
recall conjugate_function_primal

-- Semantic recall note: `lean_leansearch` did not surface a relevant project/mathlib owner theorem
-- for this exact distance-potential conjugacy, so the file follows the local Chapter 4 precedent
-- and states the proposition directly on the canonical primal conjugate surface `f∗`.

-- Proof sketch: rewrite `euclidean_distance_potential C` as the supremum over `c ∈ C` of the
-- affine functions `x ↦ ⟪x, c⟫ - 1/2 ‖c‖²`, identify the Euclidean pairing with the dual pairing
-- through `toDualMap`, and then compute the conjugate by splitting into the cases `y ∈ C` and
-- `y ∉ C`.
/-  Helper for Proposition 4.5: at a point `y ∈ C`, the distance potential reduces to
`‖y‖² / 2`. -/

lemma recovered_0
    (C : Set E) {y : E} (hy : y ∈ C) :
    euclidean_distance_potential C y = ‖y‖ ^ 2 / 2 := by
  first
  | exact _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem
  | exact _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem (C := C) (y := y) (hy := hy)
  | solve | apply _root_.euclideanDistancePotential_eq_halfNormSq_div_two_of_mem <;> assumption

#print axioms recovered_0

lemma recovered_1
    (C : Set E) {y : E} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hy : y ∉ C) :
    ∃ u : E, ∃ α : ℝ, (∀ c ∈ C, inner ℝ c u < α) ∧ α < inner ℝ y u := by
  first
  | exact _root_.existsStrictSeparatingInner
  | exact _root_.existsStrictSeparatingInner (C := C) (y := y) (hC_closed := hC_closed) (hC_convex := hC_convex) (hy := hy)
  | solve | apply _root_.existsStrictSeparatingInner <;> assumption

#print axioms recovered_1

lemma recovered_2
    (C : Set E) (hC_nonempty : C.Nonempty) (u : E) (α t : ℝ)
    (huC : ∀ c ∈ C, inner ℝ c u < α) (ht : 0 ≤ t) :
    euclidean_distance_potential C (t • u) ≤ t * α := by
  first
  | exact _root_.euclideanDistancePotential_smul_le_of_strictUpperBound
  | exact _root_.euclideanDistancePotential_smul_le_of_strictUpperBound (C := C) (hC_nonempty := hC_nonempty) (u := u) (α := α) (t := t) (huC := huC) (ht := ht)
  | solve | apply _root_.euclideanDistancePotential_smul_le_of_strictUpperBound <;> assumption

#print axioms recovered_2

theorem recovered_3
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    ((fun x ↦ (euclidean_distance_potential C x : EReal))∗) =
      fun y ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y := by
  first
  | exact _root_.conjugate_euclideanDistancePotential_eq
  | exact _root_.conjugate_euclideanDistancePotential_eq (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex)
  | solve | apply _root_.conjugate_euclideanDistancePotential_eq <;> assumption

#print axioms recovered_3

theorem recovered_4
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (y : E) :
    ((fun x ↦ (euclidean_distance_potential C x : EReal))∗) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (δ_ C) y := by
  first
  | exact _root_.conjugate_euclideanDistancePotential_apply
  | exact _root_.conjugate_euclideanDistancePotential_apply (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (y := y)
  | solve | apply _root_.conjugate_euclideanDistancePotential_apply <;> assumption

#print axioms recovered_4
end



end Recovery_F_cc66e96db8d8c9a44235b00e
