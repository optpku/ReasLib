import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.AlternatingMinimizationCompositeModel
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import ReasLib.Analysis.Optimization.CompositeModel
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_02f06031f8773f12e960f7b6





                                                                               

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

                                                                                                 
                                                                                                 
                                                                  
                                                                                            
                                                            

namespace IsAlternatingMinimizationCompositeModel

variable {f : ((i : Fin p) → Ei i) → EReal}
variable {g : (i : Fin p) → Ei i → EReal}

                                                                                  
                                       

theorem recovered_1
    (h : IsAlternatingMinimizationCompositeModel f g) :
    (effective_domain f).Nonempty := by
  first
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty (h := h)
  | solve | apply _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty <;> assumption
  | solve | symm; apply _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty <;> assumption

#print axioms IsAlternatingMinimizationCompositeModel.recovered_1
alias «f_effective_domain_nonempty» := IsAlternatingMinimizationCompositeModel.recovered_1

theorem recovered_2
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_proper
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_proper (h := h)
  | solve | apply _root_.IsAlternatingMinimizationCompositeModel.f_proper <;> assumption
  | solve | symm; apply _root_.IsAlternatingMinimizationCompositeModel.f_proper <;> assumption

#print axioms IsAlternatingMinimizationCompositeModel.recovered_2
alias «f_proper» := IsAlternatingMinimizationCompositeModel.recovered_2

instance recovered_3
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f :=
  h.f_proper


example : @IsAlternatingMinimizationCompositeModel.recovered_3 = (by first | exact @_root_.IsAlternatingMinimizationCompositeModel.instIsProperExtendedRealFunction | (apply _root_.IsAlternatingMinimizationCompositeModel.instIsProperExtendedRealFunction <;> assumption) | (intros; apply _root_.IsAlternatingMinimizationCompositeModel.instIsProperExtendedRealFunction <;> assumption)) := rfl
#print axioms IsAlternatingMinimizationCompositeModel.recovered_3
noncomputable abbrev instIsProperExtendedRealFunctionOfIsAlternatingMinimizationCompositeModel := @IsAlternatingMinimizationCompositeModel.recovered_3
end IsAlternatingMinimizationCompositeModel

end



end Recovery_F_02f06031f8773f12e960f7b6
