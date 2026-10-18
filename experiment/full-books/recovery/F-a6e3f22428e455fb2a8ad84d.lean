import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a6e3f22428e455fb2a8ad84d




                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                         
                                                                                   
                                                                                             
                       

                                                                                                  
                                     

lemma recovered_0
    (ω : E → ℝ) {x y : E} (hy_diff : DifferentiableAt ℝ ω y) :
    HasDerivAt (fun t : ℝ ↦ ω (AffineMap.lineMap y x t))
      (inner ℝ (∇ ω y) (x - y)) 0 := by
  first
  | exact _root_.lineMapDerivAtZero_eq_innerGradient
  | exact _root_.lineMapDerivAtZero_eq_innerGradient (ω := ω) (x := x) (y := y) (hy_diff := hy_diff)
  | solve | apply _root_.lineMapDerivAtZero_eq_innerGradient <;> assumption

#print axioms recovered_0

lemma recovered_1
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ ω (AffineMap.lineMap y x t)) := by
  first
  | exact _root_.strictConvexOnSegmentLineMap
  | exact _root_.strictConvexOnSegmentLineMap (ω := ω) (D := D) (hω := hω) (x := x) (y := y) (hx := hx) (hy := hy) (hxy := hxy)
  | solve | apply _root_.strictConvexOnSegmentLineMap <;> assumption

#print axioms recovered_1

lemma recovered_2
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) (hxy : x ≠ y) :
    0 < B[ω] x y := by
  first
  | exact _root_.bregmanDistance_pos_of_ne_of_strictConvexOn
  | exact _root_.bregmanDistance_pos_of_ne_of_strictConvexOn (ω := ω) (D := D) (hω := hω) (x := x) (y := y) (hx := hx) (hy := hy) (hy_diff := hy_diff) (hxy := hxy)
  | solve | apply _root_.bregmanDistance_pos_of_ne_of_strictConvexOn <;> assumption

#print axioms recovered_2

theorem recovered_3
    (ω : E → ℝ) (D : Set E) (hω : ConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) :
    0 ≤ B[ω] x y := by
  first
  | exact _root_.bregmanDistance_nonneg_of_convexOn
  | exact _root_.bregmanDistance_nonneg_of_convexOn (ω := ω) (D := D) (hω := hω) (x := x) (y := y) (hx := hx) (hy := hy) (hy_diff := hy_diff)
  | solve | apply _root_.bregmanDistance_nonneg_of_convexOn <;> assumption

#print axioms recovered_3

theorem recovered_4
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) :
    B[ω] x y = 0 ↔ x = y := by
  first
  | exact _root_.bregmanDistance_eq_zero_iff_eq_of_strictConvexOn
  | exact _root_.bregmanDistance_eq_zero_iff_eq_of_strictConvexOn (ω := ω) (D := D) (hω := hω) (x := x) (y := y) (hx := hx) (hy := hy) (hy_diff := hy_diff)
  | solve | apply _root_.bregmanDistance_eq_zero_iff_eq_of_strictConvexOn <;> assumption

#print axioms recovered_4

theorem recovered_5
    (ω : E → ℝ) (D : Set E) (hω : StrictConvexOn ℝ D ω) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) (hy_diff : DifferentiableAt ℝ ω y) :
    0 ≤ B[ω] x y ∧ (B[ω] x y = 0 ↔ x = y) := by
  first
  | exact _root_.bregmanDistance_nonneg_and_eq_zero_iff
  | exact _root_.bregmanDistance_nonneg_and_eq_zero_iff (ω := ω) (D := D) (hω := hω) (x := x) (y := y) (hx := hx) (hy := hy) (hy_diff := hy_diff)
  | solve | apply _root_.bregmanDistance_nonneg_and_eq_zero_iff <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_a6e3f22428e455fb2a8ad84d
