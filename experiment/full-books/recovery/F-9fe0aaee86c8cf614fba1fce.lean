import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import ReasLib.Analysis.Optimization.SymmetricFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9fe0aaee86c8cf614fba1fce




                                                                               

universe u

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

                                                                                            
                                                                                                
                                                                                               
                                                                                                  
                                                      

                                                                                                  
                                                                                                   


def recovered_1 (𝒜 : Set (Matrix.orthogonalGroup ι ℝ)) :
    IsSymmetricFunction 𝒜 (fun _ : ι → ℝ ↦ (0 : EReal)) := by
  refine
    { toIsProperExtendedRealFunction := ?_
      map_smul := ?_ }
  · refine
      { ne_bot := ?_
        effective_domain_nonempty := ?_ }
    ·                                                                                              
      intro x
      simp
    ·                                                                                            
      refine ⟨0, ?_⟩
      simp [effective_domain]
  ·                                                                                              
    intro A hA x
    simp


#print axioms recovered_1
example : @recovered_1 = @_root_.IsSymmetricFunction.zero_instance := rfl
end



end Recovery_F_9fe0aaee86c8cf614fba1fce
