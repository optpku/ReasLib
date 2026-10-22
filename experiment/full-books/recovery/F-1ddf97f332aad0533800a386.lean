import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_11
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.ProximalGradientStepsize
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1ddf97f332aad0533800a386




                                                                               

noncomputable section

section

                                                                

                                                          
                                                                                      
                                                                  
                                                                                            
                                                                                                
                                                                         

       
                                                                  
                                                      
                                                                                 

                                                                                           
                                                                                                
                    

                                                                                          
                                                                   

abbrev recovered_0 (Lf : NNReal) :=
  { barL : PosReal // (Lf : ℝ) / 2 < (barL : ℝ) }


example : @recovered_0 = (by first | exact @_root_.ProximalGradientConstantStepsizeParameter | (apply _root_.ProximalGradientConstantStepsizeParameter <;> assumption) | (intros; apply _root_.ProximalGradientConstantStepsizeParameter <;> assumption)) := rfl
#print axioms recovered_0
namespace ProximalGradientConstantStepsizeParameter


theorem recovered_1 {Lf : NNReal} (barL : ProximalGradientConstantStepsizeParameter Lf) :
    (Lf : ℝ) / 2 < (barL : ℝ) := by
  first
  | exact _root_.ProximalGradientConstantStepsizeParameter.lower_bound
  | exact _root_.ProximalGradientConstantStepsizeParameter.lower_bound (Lf := Lf) (barL := barL)
  | solve | apply _root_.ProximalGradientConstantStepsizeParameter.lower_bound <;> assumption
  | solve | symm; apply _root_.ProximalGradientConstantStepsizeParameter.lower_bound <;> assumption

#print axioms ProximalGradientConstantStepsizeParameter.recovered_1
end ProximalGradientConstantStepsizeParameter

variable {Lf : NNReal}

                                                                                             
                                                                   
#check (Function.const ℕ : PosReal → ℕ → PosReal)

end


end


end Recovery_F_1ddf97f332aad0533800a386
