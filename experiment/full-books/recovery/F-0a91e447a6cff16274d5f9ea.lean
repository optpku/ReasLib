import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_14
import ReasLib.Analysis.Optimization.FermatWeber
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0a91e447a6cff16274d5f9ea



                                                                               

open scoped BigOperators

section

variable {m : ℕ} {α : Type*}
variable [PseudoMetricSpace α]

                                                                                            
                                                                                                  
                                                                                                 

                                                                                              
                                                                                               
                                                                                               
                                                                                             
          

def recovered_0
    (ω : Fin m → ℝ) (a : Fin m → α) :
    α → ℝ :=
  fun x ↦ ∑ i, ω i * dist x (a i)

                                                                                              
                                                                                                 
                      

example : @recovered_0 = (by first | exact @_root_.fermatWeberObjective | (apply _root_.fermatWeberObjective <;> assumption) | (intros; apply _root_.fermatWeberObjective <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (ω : Fin m → ℝ) (a : Fin m → α) (x : α) :
    fermatWeberObjective ω a x = ∑ i, ω i * dist x (a i) := by
  first
  | exact _root_.fermatWeberObjective_apply
  | exact _root_.fermatWeberObjective_apply (ω := ω) (a := a) (x := x)
  | solve | apply _root_.fermatWeberObjective_apply <;> assumption
  | solve | symm; apply _root_.fermatWeberObjective_apply <;> assumption

#print axioms recovered_1
section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

                                                                                            
                  
                                                                                                 
                                                                                                 

@[simp] theorem recovered_2
    (ω : Fin m → ℝ) (a : Fin m → E) (x : E) :
    fermatWeberObjective ω a x = ∑ i, ω i * ‖x - a i‖ := by
  first
  | exact _root_.fermatWeberObjective_apply_eq_sum_norm
  | exact _root_.fermatWeberObjective_apply_eq_sum_norm (ω := ω) (a := a) (x := x)
  | solve | apply _root_.fermatWeberObjective_apply_eq_sum_norm <;> assumption
  | solve | symm; apply _root_.fermatWeberObjective_apply_eq_sum_norm <;> assumption

#print axioms recovered_2
end SeminormedAddCommGroup

section Real

                                                                                                
                             
                                                                                            
                                      

@[simp] theorem recovered_3
    (a : Fin m → ℝ) (x : ℝ) :
    fermatWeberObjective (fun _ : Fin m ↦ (1 : ℝ)) a x = ∑ i, |x - a i| := by
  first
  | exact _root_.fermatWeberObjective_one_apply_eq_sum_abs
  | exact _root_.fermatWeberObjective_one_apply_eq_sum_abs (a := a) (x := x)
  | solve | apply _root_.fermatWeberObjective_one_apply_eq_sum_abs <;> assumption
  | solve | symm; apply _root_.fermatWeberObjective_one_apply_eq_sum_abs <;> assumption

#print axioms recovered_3
end Real

end



end Recovery_F_0a91e447a6cff16274d5f9ea
