import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Convex.EffectiveDomain
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dbb35311f73002d6893d6b00



                                                                               

universe u

section

variable {E : Type u}

                                                                                               
                                                                                  

def recovered_0 (f : E → EReal) : Set E := {x | f x < ⊤}

                                                                                         
                        
                                                                                                 
       

example : @recovered_0 = (by first | exact @_root_.effective_domain | (apply _root_.effective_domain <;> assumption) | (intros; apply _root_.effective_domain <;> assumption)) := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 {f : E → EReal} {x : E} :
    x ∈ effective_domain f ↔ f x < ⊤ := by
  first
  | exact _root_.mem_effective_domain
  | exact _root_.mem_effective_domain (f := f) (x := x)
  | solve | apply _root_.mem_effective_domain <;> assumption
  | solve | symm; apply _root_.mem_effective_domain <;> assumption

#print axioms recovered_1
end



end Recovery_F_dbb35311f73002d6893d6b00
