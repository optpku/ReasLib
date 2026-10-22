import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import ReasLib.Analysis.Optimization.ConditionalGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4ad968f9980f2b13ef325373





                                                                               

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                            
                                                                                               
                                                                                     
                                                                                               
                                                                                               
                                                                                              
                                                                                                 
                                                                                       

                                                                                               
                                                                                                    
                                                                                               
                                              


def recovered_1 {f : E → EReal} {C : Set E} (h : IsConditionalGradientProblem f C) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := by
    rcases h.constraint_nonempty with ⟨x, hx⟩
    exact ⟨x, h.feasible_subset_effective_domain hx⟩

                                                                                   
                                                                                               
                                                                                               
                           

#print axioms recovered_1
example : @recovered_1 = @_root_.IsConditionalGradientProblem.isProperExtendedRealFunction := rfl

theorem IsConditionalGradientProblem.recovered_2
    {f : E → EReal} {C : Set E} (h : IsConditionalGradientProblem f C) :
    C ⊆ interior (effective_domain f) := by
  first
  | exact _root_.IsConditionalGradientProblem.feasible_subset_interior_effective_domain
  | exact _root_.IsConditionalGradientProblem.feasible_subset_interior_effective_domain (f := f) (C := C) (h := h)
  | solve | apply _root_.IsConditionalGradientProblem.feasible_subset_interior_effective_domain <;> assumption
  | solve | symm; apply _root_.IsConditionalGradientProblem.feasible_subset_interior_effective_domain <;> assumption

#print axioms IsConditionalGradientProblem.recovered_2
alias «IsConditionalGradientProblem».«feasible_subset_interior_effective_domain» := IsConditionalGradientProblem.recovered_2
end



end Recovery_F_4ad968f9980f2b13ef325373
