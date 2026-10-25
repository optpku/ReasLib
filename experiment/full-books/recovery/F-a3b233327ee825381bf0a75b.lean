import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Analysis.Optimization.Coercive
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a3b233327ee825381bf0a75b




                                                                               

universe u

open Filter Metric
open scoped Topology

variable {E : Type u}

                                                                                                
          

section

variable [NormedAddCommGroup E]

                                                                                              
                                  

section

variable [ProperSpace E] {f : E → EReal}

                                                                                       
                                                                                            
                
                                                                                             
                    

theorem IsCoerciveExtendedRealFunction.recovered_2
    (hf : IsCoerciveExtendedRealFunction f) : Tendsto f (cocompact E) (𝓝 (⊤ : EReal)) := by
  first
  | exact _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact
  | exact _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact (hf := hf)
  | solve | apply _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact <;> assumption
  | solve | symm; apply _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact <;> assumption

#print axioms IsCoerciveExtendedRealFunction.recovered_2

instance recovered_3 [hf : IsCoerciveExtendedRealFunction f] :
    Fact (Tendsto f (cocompact E) (𝓝 (⊤ : EReal))) where
  out := hf.tendsto_top_cocompact


example : @recovered_3 = (by first | exact @_root_.instFactTendstoTopCocompact | (apply _root_.instFactTendstoTopCocompact <;> assumption) | (intros; apply _root_.instFactTendstoTopCocompact <;> assumption)) := rfl
#print axioms recovered_3
end

end



end Recovery_F_a3b233327ee825381bf0a75b
