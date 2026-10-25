import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic.Recall
import ReasLib.Analysis.Convex.IntrinsicInterior
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_519b91126c27967f555cc37c




                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

  
                                                                                    
                      
  
recall intrinsicInterior
recall mem_intrinsicInterior

  
                                                                                           
                                                                                                
                                                                 
  
                                                                                                   
                                                                                                
                                                                          

theorem recovered_0 {s : Set E} {x : E} :
    x ∈ intrinsicInterior ℝ s ↔
      x ∈ affineSpan ℝ s ∧
        ∃ ε > 0, Metric.closedBall x ε ∩ affineSpan ℝ s ⊆ s := by
  first
  | exact _root_.mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset
  | exact _root_.mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset (s := s) (x := x)
  | solve | apply _root_.mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset <;> assumption
  | solve | symm; apply _root_.mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset <;> assumption

#print axioms recovered_0
end



end Recovery_F_519b91126c27967f555cc37c
