import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fe6704a26ca35e90f402d236



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

  
                                                                               
                                                                 
                                              
                                                                                         
                                                                                                
  

                                                                                             
                                                                                              
                
                                                                                
                                                                                           
                                                                                                
                                                                                                 
                                                                              

theorem recovered_0
    {f : E → EReal} (hdom : (effective_domain f).Nonempty) {x : E} :
    IsMinOn f Set.univ x ↔ 0 ∈ subdifferential f x := by
  first
  | exact _root_.isMinOn_univ_iff_zero_mem_subdifferential
  | exact _root_.isMinOn_univ_iff_zero_mem_subdifferential (f := f) (hdom := hdom) (x := x)
  | solve | apply _root_.isMinOn_univ_iff_zero_mem_subdifferential <;> assumption

#print axioms recovered_0
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                            
                                                                                               
                                                                    

                                                                                    
                                                                                         

theorem recovered_1
    {f : E → ℝ} {x : E} :
    IsMinOn f Set.univ x ↔ (0 : StrongDual ℝ E) ∈ subdifferentialAt f x := by
  first
  | exact _root_.isMinOn_univ_iff_zero_mem_subdifferentialAt
  | exact _root_.isMinOn_univ_iff_zero_mem_subdifferentialAt (f := f) (x := x)
  | solve | apply _root_.isMinOn_univ_iff_zero_mem_subdifferentialAt <;> assumption

#print axioms recovered_1
end



end Recovery_F_fe6704a26ca35e90f402d236
