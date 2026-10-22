import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Assumption_13_17
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_5
import ReasLib.Analysis.Optimization.BoundarySolution
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_79d6482732430e52a166e44e




                                                                               

universe u

section

variable {E : Type u} {α : Type*} [Preorder α]
variable [TopologicalSpace E] [AddCommMonoid E] [SMul ℝ E]

                                                                                                  
                                              

                                                                                                  
                                                                                                
                                                                                                
                                                                            
                                                     

                                                                                                 
                                                                                                   
                                                                

                                                                                                 
                                                                                                  
                               


instance recovered_1
    {F : E → α} {Ω : Set E} {xStar : E}
    [h : IsBoundaryNonExtremeOptimalSolution F Ω xStar] :
    Fact (xStar ∈ constrained_problem_solutions F Ω) where
  out := h.mem_constrained_problem_solutions


example : @recovered_1 = (by first | exact @_root_.IsBoundaryNonExtremeOptimalSolution.instFactMemConstrainedProblemSolutions | (apply _root_.IsBoundaryNonExtremeOptimalSolution.instFactMemConstrainedProblemSolutions <;> assumption) | (intros; apply _root_.IsBoundaryNonExtremeOptimalSolution.instFactMemConstrainedProblemSolutions <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev instFactMemConstrainedProblemSolutionsOfIsBoundaryNonExtremeOptimalSolution := @recovered_1
end



end Recovery_F_79d6482732430e52a166e44e
