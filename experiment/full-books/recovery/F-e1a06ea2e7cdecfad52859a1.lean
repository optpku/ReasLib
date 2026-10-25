import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import ReasLib.Analysis.Convex.Subdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e1a06ea2e7cdecfad52859a1




                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                                
                                                                                            
                                                                                           
                                                                                                   
            

                                                                                               
                                                                                               
                                                                            


instance recovered_1 {f : E → EReal} {C : Set E} :
    CoeFun (SubgradientSelection f C) (fun _ ↦ ↥C → Module.Dual ℝ E) where
  coe s := s.toFun


#print axioms recovered_1
example {f : E → EReal} {C : Set E} (s : SubgradientSelection f C) (x : C) :
    s x = SubgradientSelection.eval s x := rfl
end



end Recovery_F_e1a06ea2e7cdecfad52859a1
