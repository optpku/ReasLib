import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_12
import ReasLib.Analysis.Convex.Segment
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_072706e098d478ed3dcb942d



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                            
                                                                                           
                                                                
#check (segment ℝ)

                                                                                               
                                                                                   
                                                                                              
                                  

theorem recovered_0 {x y z : E} :
    z ∈ segment ℝ x y ↔
      ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  first
  | exact _root_.mem_segment_iff_exists_real
  | exact _root_.mem_segment_iff_exists_real (x := x) (y := y) (z := z)
  | solve | apply _root_.mem_segment_iff_exists_real <;> assumption

#print axioms recovered_0

def recovered_1 (x y : E) : Set E :=
  openSegment ℝ x y \ {x}

                                                                                                 
                                                       
                                                                                         
                 

example : @recovered_1 = @_root_.openLineSegment := rfl
#print axioms recovered_1

theorem recovered_2 {x y : E} (hxy : x ≠ y) :
    openLineSegment x y = openSegment ℝ x y := by
  first
  | exact _root_.openLineSegment_eq_openSegment
  | exact _root_.openLineSegment_eq_openSegment (x := x) (y := y) (hxy := hxy)
  | solve | apply _root_.openLineSegment_eq_openSegment <;> assumption

#print axioms recovered_2

theorem recovered_3 {x y z : E} (hxy : x ≠ y) :
    z ∈ openLineSegment x y ↔
      ∃ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ α • x + (1 - α) • y = z := by
  first
  | exact _root_.mem_openLineSegment_iff
  | exact _root_.mem_openLineSegment_iff (x := x) (y := y) (z := z) (hxy := hxy)
  | solve | apply _root_.mem_openLineSegment_iff <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : E) :
    openLineSegment x x = (∅ : Set E) := by
  first
  | exact _root_.openLineSegment_self
  | exact _root_.openLineSegment_self (x := x)
  | solve | apply _root_.openLineSegment_self <;> assumption

#print axioms recovered_4
end



end Recovery_F_072706e098d478ed3dcb942d
