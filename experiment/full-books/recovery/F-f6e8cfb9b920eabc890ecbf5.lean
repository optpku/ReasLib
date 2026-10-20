import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_5
import ReasLib.Analysis.Convex.Subdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f6e8cfb9b920eabc890ecbf5



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                                  
                                                                                                
                                                                                               
                                                                                        
                                                  

                                                                                               
                                                                                                   

def recovered_0 (f : E → EReal) : Set E :=
  {x | (subdifferential f x).Nonempty}

                                                 
                                                                                        

example : @recovered_0 = (by first | exact @_root_.subdifferential_domain | (apply _root_.subdifferential_domain <;> assumption) | (intros; apply _root_.subdifferential_domain <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {f : E → EReal} {x : E} :
    x ∈ subdifferential_domain f ↔ (subdifferential f x).Nonempty := by
  first
  | exact _root_.mem_subdifferential_domain
  | exact _root_.mem_subdifferential_domain (f := f) (x := x)
  | solve | apply _root_.mem_subdifferential_domain <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_domain <;> assumption

#print axioms recovered_1

theorem recovered_2 {f : E → EReal} :
    subdifferential_domain f ⊆ effective_domain f := by
  first
  | exact _root_.subdifferential_domain_subset_effective_domain
  | exact _root_.subdifferential_domain_subset_effective_domain (f := f)
  | solve | apply _root_.subdifferential_domain_subset_effective_domain <;> assumption
  | solve | symm; apply _root_.subdifferential_domain_subset_effective_domain <;> assumption

#print axioms recovered_2
end



end Recovery_F_f6e8cfb9b920eabc890ecbf5
