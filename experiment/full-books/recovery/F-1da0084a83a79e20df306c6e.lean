import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import ReasLib.Analysis.InnerProductSpace.MetricProjection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1da0084a83a79e20df306c6e



                                                                               

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

local notation "P" => projectionPoint C hC_nonempty hC_closed hC_convex

                                                                                                   
                                                                                                    
                                                               
                                                                                              
                                                                                         

theorem recovered_0 (v w : E) :
    inner ℝ (P v - P w) (v - w) ≥ ‖P v - P w‖ ^ 2 := by
  first
  | exact _root_.metricProjection_firmly_nonexpansive
  | exact _root_.metricProjection_firmly_nonexpansive (v := v) (w := w)
  | solve | apply _root_.metricProjection_firmly_nonexpansive <;> assumption
  | solve | symm; apply _root_.metricProjection_firmly_nonexpansive <;> assumption

#print axioms recovered_0

lemma recovered_1 (x y : E) :
    ‖P x - P y‖ ≤ ‖x - y‖ := by
  first
  | exact _root_.projectionPoint_norm_sub_le
  | exact _root_.projectionPoint_norm_sub_le (x := x) (y := y)
  | solve | apply _root_.projectionPoint_norm_sub_le <;> assumption
  | solve | symm; apply _root_.projectionPoint_norm_sub_le <;> assumption

#print axioms recovered_1

theorem recovered_2 :
    LipschitzWith 1 P := by
  first
  | exact _root_.metricProjection_nonexpansive
  | solve | apply _root_.metricProjection_nonexpansive <;> assumption
  | solve | symm; apply _root_.metricProjection_nonexpansive <;> assumption

#print axioms recovered_2
end



end Recovery_F_1da0084a83a79e20df306c6e
