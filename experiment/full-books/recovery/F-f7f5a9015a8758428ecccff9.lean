import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_38
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Normed.StrongDual
import ReasLib.Analysis.Optimization.ProjectedSubgradientAssumptions
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7f5a9015a8758428ecccff9





                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                 
                                                                                                 
                                                                         
                                                                                
                                                                                                  
                                                       

                                                                                            
                                                                                                
                                                                                               


instance recovered_1 {m : ℕ} {f : Fin m → E → EReal} {C : Set E} :
    CoeOut (IncrementalProjectedSubgradientAssumptions f C) ℝ where
  coe h := h.L


#print axioms recovered_1
example {m : ℕ} {f : Fin m → E → EReal} {C : Set E} (h : IncrementalProjectedSubgradientAssumptions f C) :
    (h : ℝ) = IncrementalProjectedSubgradientAssumptions.bound h := rfl
end



end Recovery_F_f7f5a9015a8758428ecccff9
