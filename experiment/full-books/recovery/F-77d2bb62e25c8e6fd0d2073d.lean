import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_13
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_77d2bb62e25c8e6fd0d2073d




                                                                               

noncomputable section

universe u

open scoped Pointwise RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                                 
                                                

                                                                                   
                                                                            
                                                                           
                                                       
                                            
                                              

                                                                                             
                                                                                              
                                                                                                  
                                                                                                  
                                                                              

                                                                                              
                                                                                         
                                                                                                
                 
                                                                        
                           
                                                                                    
                                                                                                
                                                                                            
                                                                                        
                                                                                                   
                                                                                              
                        

theorem recovered_0
    (g : E → EReal) (c : ℝ) (hc : -1 < c) (a x : E) :
    prox[g + fun u ↦ (((c / 2 : ℝ) * ‖u‖ ^ 2 + ⟪a, u⟫ : ℝ) : EReal)] x =
      prox[((c + 1)⁻¹ : EReal) • g] (((c + 1)⁻¹) • (x - a)) := by
  first
  | exact _root_.proximal_mapping_quadratic_perturbation
  | exact _root_.proximal_mapping_quadratic_perturbation (g := g) (c := c) (hc := hc) (a := a) (x := x)
  | solve | apply _root_.proximal_mapping_quadratic_perturbation <;> assumption
  | solve | symm; apply _root_.proximal_mapping_quadratic_perturbation <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_77d2bb62e25c8e6fd0d2073d
