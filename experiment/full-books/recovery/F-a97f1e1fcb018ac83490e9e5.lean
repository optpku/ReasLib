import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_59
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import ReasLib.Analysis.Optimization.ConstrainedProblem
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a97f1e1fcb018ac83490e9e5



                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                             
                                                                                                
                                                                                          
                                                                                             
                                                                                                 
                                                                                

                                                                                               
                                                                                          


theorem IsConvexLipschitzConstrainedMinimizationProblem.recovered_1
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    IsProperExtendedRealFunction h.toEReal := by
  first
  | exact _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper
  | exact _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper (h := h) (C := C) (ℓh := ℓh) (hproblem := hproblem)
  | solve | apply _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper <;> assumption
  | solve | symm; apply _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper <;> assumption

#print axioms IsConvexLipschitzConstrainedMinimizationProblem.recovered_1

theorem IsConvexLipschitzConstrainedMinimizationProblem.recovered_2
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    LowerSemicontinuous h.toEReal := by
  first
  | exact _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous
  | exact _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous (h := h) (C := C) (ℓh := ℓh) (hproblem := hproblem)
  | solve | apply _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous <;> assumption
  | solve | symm; apply _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous <;> assumption

#print axioms IsConvexLipschitzConstrainedMinimizationProblem.recovered_2

theorem IsConvexLipschitzConstrainedMinimizationProblem.recovered_3
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    is_convex_function h.toEReal := by
  first
  | exact _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex
  | exact _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex (h := h) (C := C) (ℓh := ℓh) (hproblem := hproblem)
  | solve | apply _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex <;> assumption
  | solve | symm; apply _root_.IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex <;> assumption

#print axioms IsConvexLipschitzConstrainedMinimizationProblem.recovered_3
end



end Recovery_F_a97f1e1fcb018ac83490e9e5
