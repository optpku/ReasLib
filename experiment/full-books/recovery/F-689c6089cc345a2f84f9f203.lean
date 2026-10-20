import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_21
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import ReasLib.Analysis.InnerProductSpace.MetricProjection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_689c6089cc345a2f84f9f203



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

local notation "Pₛ" => metricProjection C hC_nonempty hC_closed hC_convex
local notation "P" => fun x ↦ (Pₛ x : E)

                                                                                        
                                                                                               
                                                                                                  
                                                            
                                         

                                                                                  
                                                                                        
                                                                                               
                                                                                                
                                                                          
                                                                                                
                                                                                           
                              

theorem recovered_0 (x : E) (lam : ℝ) (hlam : 0 ≤ lam) :
    P (P x + lam • (x - P x)) = P x := by
  first
  | exact _root_.metricProjection_add_smul_sub_metricProjection_eq
  | exact _root_.metricProjection_add_smul_sub_metricProjection_eq (x := x) (lam := lam) (hlam := hlam)
  | solve | apply _root_.metricProjection_add_smul_sub_metricProjection_eq <;> assumption
  | solve | symm; apply _root_.metricProjection_add_smul_sub_metricProjection_eq <;> assumption

#print axioms recovered_0
end



end Recovery_F_689c6089cc345a2f84f9f203
