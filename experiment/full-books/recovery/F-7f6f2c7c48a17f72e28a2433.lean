import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import ReasLib.Analysis.Optimization.Coercive
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7f6f2c7c48a17f72e28a2433




                                                                               

universe u

open Set Filter

variable {E : Type u} [NormedAddCommGroup E] [ProperSpace E]

section

                                                                                    
                                                                                                  
                                                                     
                                                                                               
                                                                                                  
                                                                 
                                                                                                  
                                                                                         
                    

theorem recovered_0 (f : E → EReal) {S : Set E}
    (hf : LowerSemicontinuous f) (hcoercive : IsCoerciveExtendedRealFunction f)
    (hS_closed : IsClosed S) (hS_dom : (S ∩ effective_domain f).Nonempty) :
    ∃ x ∈ S, IsMinOn f S x := by
  first
  | exact _root_.attains_min_on_closed_set_of_coercive
  | exact _root_.attains_min_on_closed_set_of_coercive (f := f) (S := S) (hf := hf) (hcoercive := hcoercive) (hS_closed := hS_closed) (hS_dom := hS_dom)
  | solve | apply _root_.attains_min_on_closed_set_of_coercive <;> assumption
  | solve | symm; apply _root_.attains_min_on_closed_set_of_coercive <;> assumption

#print axioms recovered_0
end



end Recovery_F_7f6f2c7c48a17f72e28a2433
