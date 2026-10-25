import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_2
import ReasLib.Analysis.Convex.Separation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_94e7953e205577e038059bd6



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                   
                                                                                                  
                                                                                                   
                                                                                       
                                                              

                                                   
                                                                                         
                                                                                                
                                                                                      
                                                                                                
                                                    
                                                                                             
                                                                                                
                          

theorem recovered_0 {C : Set E} {y : E} (hC_nonempty : C.Nonempty)
    (hC_convex : Convex ℝ C) (hy : y ∉ interior C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∀ x ∈ C, p x ≤ p y := by
  first
  | exact _root_.supporting_hyperplane_of_not_mem_interior
  | exact _root_.supporting_hyperplane_of_not_mem_interior (C := C) (y := y) (hC_nonempty := hC_nonempty) (hC_convex := hC_convex) (hy := hy)
  | solve | apply _root_.supporting_hyperplane_of_not_mem_interior <;> assumption
  | solve | symm; apply _root_.supporting_hyperplane_of_not_mem_interior <;> assumption

#print axioms recovered_0
end



end Recovery_F_94e7953e205577e038059bd6
