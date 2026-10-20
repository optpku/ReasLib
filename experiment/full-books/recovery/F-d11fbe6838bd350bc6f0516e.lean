import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.SubgradientNormBound
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d11fbe6838bd350bc6f0516e



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                                                                               
                                                                               
                                                                                               
                                                                                                  
                              

                                                                                              
                                                                                         
         


instance recovered_1 {f : E → EReal} {C : Set E} : CoeOut (SubgradientNormBoundOn f C) ℝ where
  coe h := h.L_f


#print axioms recovered_1
example {f : E → EReal} {C : Set E} (h : SubgradientNormBoundOn f C) :
    (h : ℝ) = SubgradientNormBoundOn.bound h := rfl
end



end Recovery_F_d11fbe6838bd350bc6f0516e
