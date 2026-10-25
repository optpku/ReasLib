import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_11
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3755fe2d0a12ebb4b485852a




                                                                               

noncomputable section

universe u

open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                              

                                                                                        
                                                                                              
                                                                                           
                           
                                                                                              
                                                                                    

                                                                                              
                                                                                                  
                                                                                            

                                                                                              
                                                                                                
                                                                                              
                                           
                                                                                            
                                                                                             
                                                                                        
                                                                                               
            

theorem recovered_0
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (a x : E) :
    prox[fun y ↦ g (lam • y + a)] x =
      (fun z ↦ lam⁻¹ • (z - a)) ''
        prox[((lam ^ 2 : ℝ) : EReal) • g] (lam • x + a) := by
  first
  | exact _root_.proximal_mapping_scaling_translation
  | exact _root_.proximal_mapping_scaling_translation (g := g) (lam := lam) (hlam := hlam) (a := a) (x := x)
  | solve | apply _root_.proximal_mapping_scaling_translation <;> assumption
  | solve | symm; apply _root_.proximal_mapping_scaling_translation <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_3755fe2d0a12ebb4b485852a
