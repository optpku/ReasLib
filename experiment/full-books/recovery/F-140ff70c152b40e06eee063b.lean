import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26.Halfspace
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_140ff70c152b40e06eee063b




noncomputable section

open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Helper for Lemma 6.26: a half-space is convex because the defining inner-product inequality is
preserved under convex combinations. -/

lemma recovered_0 (a : E) (α : ℝ) : Convex ℝ (halfSpace a α) := by
  first
  | exact _root_.convex_halfSpace_owner
  | exact _root_.convex_halfSpace_owner (a := a) (α := α)
  | solve | apply _root_.convex_halfSpace_owner <;> assumption

#print axioms recovered_0

lemma recovered_1
    (a x : E) (α : ℝ) (ha : a ≠ 0) :
    x - (((inner ℝ a x - α) / ‖a‖ ^ (2 : ℕ)) • a) ∈ halfSpace a α := by
  first
  | exact _root_.halfSpace_active_correction_mem
  | exact _root_.halfSpace_active_correction_mem (a := a) (x := x) (α := α) (ha := ha)
  | solve | apply _root_.halfSpace_active_correction_mem <;> assumption

#print axioms recovered_1

lemma recovered_2
    (a x y : E) (α : ℝ) (ha : a ≠ 0) (hy : y ∈ halfSpace a α) (hx : α < inner ℝ a x) :
    ‖x - (x - (((inner ℝ a x - α) / ‖a‖ ^ (2 : ℕ)) • a))‖ ≤ ‖x - y‖ := by
  first
  | exact _root_.halfSpace_active_correction_distance_le
  | exact _root_.halfSpace_active_correction_distance_le (a := a) (x := x) (y := y) (α := α) (ha := ha) (hy := hy) (hx := hx)
  | solve | apply _root_.halfSpace_active_correction_distance_le <;> assumption

#print axioms recovered_2

lemma recovered_3
    (a x : E) (α : ℝ) (ha : a ≠ 0) :
    P[halfSpace a α] x =
      {x - (((⟪a, x⟫ - α)⁺ / ‖a‖ ^ (2 : ℕ)) • a)} := by
  first
  | exact _root_.projection_mapping_halfSpace_eq_singleton_positivePartCorrection
  | exact _root_.projection_mapping_halfSpace_eq_singleton_positivePartCorrection (a := a) (x := x) (α := α) (ha := ha)
  | solve | apply _root_.projection_mapping_halfSpace_eq_singleton_positivePartCorrection <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_140ff70c152b40e06eee063b
