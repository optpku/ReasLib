import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import ReasLib.Analysis.InnerProductSpace.MetricProjection
import ReasLib.Analysis.InnerProductSpace.SquaredDistance
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_125c1fcd9d49991396e97826





                                                                               

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                                  
                                                                                                 
                                                                                
                                                                             
                                                                                        
                                                                                            
                                                             

                                                                                               
                                   

noncomputable def recovered_0 [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) : E → C :=
  fun x ↦
    let hp :=
      exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_closed.isComplete hC_convex x
    ⟨Classical.choose hp, (Classical.choose_spec hp).1⟩

                                                                                          
                                                                                                
                                                                                    

example : @recovered_0 = (by first | exact @_root_.metricProjection | (apply _root_.metricProjection <;> assumption) | (intros; apply _root_.metricProjection <;> assumption)) := rfl
#print axioms recovered_0

noncomputable def recovered_1 (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) : E → C :=
  fun x ↦
    let hp := exists_norm_eq_iInf_of_complete_convex hC_nonempty hC_complete hC_convex x
    ⟨Classical.choose hp, (Classical.choose_spec hp).1⟩


example : @recovered_1 = (by first | exact @_root_.metricProjectionOfComplete | (apply _root_.metricProjectionOfComplete <;> assumption) | (intros; apply _root_.metricProjectionOfComplete <;> assumption)) := rfl
#print axioms recovered_1
section ProjectionData

variable [CompleteSpace E]

                                                                                              
                                                                                        
                      

noncomputable abbrev recovered_2 (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) : E → E :=
  fun x ↦ (metricProjection C hC_nonempty hC_closed hC_convex x : E)



example : @recovered_2 = (by first | exact @_root_.projectionPoint | (apply _root_.projectionPoint <;> assumption) | (intros; apply _root_.projectionPoint <;> assumption)) := rfl
#print axioms recovered_2
end ProjectionData

section ProjectionOfComplete

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_complete : IsComplete C)
    (hC_convex : Convex ℝ C)

local notation "P" => metricProjectionOfComplete C hC_nonempty hC_complete hC_convex

                                                                                      

theorem recovered_3 (x : E) :
    ‖x - (P x : E)‖ = ⨅ w : C, ‖x - w‖ := by
  first
  | exact _root_.norm_sub_metricProjectionOfComplete_eq_iInf
  | exact _root_.norm_sub_metricProjectionOfComplete_eq_iInf (x := x)
  | solve | apply _root_.norm_sub_metricProjectionOfComplete_eq_iInf <;> assumption
  | solve | symm; apply _root_.norm_sub_metricProjectionOfComplete_eq_iInf <;> assumption

#print axioms recovered_3

theorem recovered_4 (x w : E) (hw : w ∈ C) :
    inner ℝ (x - (P x : E)) (w - (P x : E)) ≤ 0 := by
  first
  | exact _root_.inner_sub_metricProjectionOfComplete_le_zero
  | exact _root_.inner_sub_metricProjectionOfComplete_le_zero (x := x) (w := w) (hw := hw)
  | solve | apply _root_.inner_sub_metricProjectionOfComplete_le_zero <;> assumption
  | solve | symm; apply _root_.inner_sub_metricProjectionOfComplete_le_zero <;> assumption

#print axioms recovered_4

theorem recovered_5 (x : E) :
    infDist x C = dist x (P x) := by
  first
  | exact _root_.infDist_eq_dist_metricProjectionOfComplete
  | exact _root_.infDist_eq_dist_metricProjectionOfComplete (x := x)
  | solve | apply _root_.infDist_eq_dist_metricProjectionOfComplete <;> assumption
  | solve | symm; apply _root_.infDist_eq_dist_metricProjectionOfComplete <;> assumption

#print axioms recovered_5

theorem recovered_6 [CompleteSpace E]
    (hC_closed : IsClosed C) (x : E) :
    metricProjection C hC_nonempty hC_closed hC_convex x =
      metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x := by
  first
  | exact _root_.metricProjection_eq_metricProjectionOfComplete
  | exact _root_.metricProjection_eq_metricProjectionOfComplete (hC_closed := hC_closed) (x := x)
  | solve | apply _root_.metricProjection_eq_metricProjectionOfComplete <;> assumption
  | solve | symm; apply _root_.metricProjection_eq_metricProjectionOfComplete <;> assumption

#print axioms recovered_6

theorem recovered_7 [CompleteSpace E]
    (hC_closed : IsClosed C) (x : E) :
    Pp[C, hC_nonempty, hC_closed, hC_convex] x =
      (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E) := by
  first
  | exact _root_.projectionPoint_eq_metricProjectionOfComplete
  | exact _root_.projectionPoint_eq_metricProjectionOfComplete (hC_closed := hC_closed) (x := x)
  | solve | apply _root_.projectionPoint_eq_metricProjectionOfComplete <;> assumption
  | solve | symm; apply _root_.projectionPoint_eq_metricProjectionOfComplete <;> assumption

#print axioms recovered_7
end ProjectionOfComplete

section Projection

variable [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

local notation "P" => projectionPoint C hC_nonempty hC_closed hC_convex

                                                                     
                                                                                                 
            
                                                                      

theorem recovered_8 (x : E) :
    ‖x - P x‖ = ⨅ w : C, ‖x - w‖ := by
  first
  | exact _root_.norm_sub_metricProjection_eq_iInf
  | exact _root_.norm_sub_metricProjection_eq_iInf (x := x)
  | solve | apply _root_.norm_sub_metricProjection_eq_iInf <;> assumption
  | solve | symm; apply _root_.norm_sub_metricProjection_eq_iInf <;> assumption

#print axioms recovered_8

theorem recovered_9 (x w : E) (hw : w ∈ C) :
    inner ℝ (x - P x) (w - P x) ≤ 0 := by
  first
  | exact _root_.inner_sub_metricProjection_le_zero
  | exact _root_.inner_sub_metricProjection_le_zero (x := x) (w := w) (hw := hw)
  | solve | apply _root_.inner_sub_metricProjection_le_zero <;> assumption
  | solve | symm; apply _root_.inner_sub_metricProjection_le_zero <;> assumption

#print axioms recovered_9

theorem recovered_10 (x : E) :
    infDist x C = dist x (P x) := by
  first
  | exact _root_.infDist_eq_dist_metricProjection
  | exact _root_.infDist_eq_dist_metricProjection (x := x)
  | solve | apply _root_.infDist_eq_dist_metricProjection <;> assumption
  | solve | symm; apply _root_.infDist_eq_dist_metricProjection <;> assumption

#print axioms recovered_10
section Gradient

variable [FiniteDimensional ℝ E]

                                                             
                                                                                            
             

theorem recovered_11 (x h : E) :
    let p := P x
    let r := (infDist (x + h) C) ^ (2 : ℕ) / 2 - (infDist x C) ^ (2 : ℕ) / 2 -
      inner ℝ (x - p) h
    0 ≤ r ∧ r ≤ ‖h‖ ^ (2 : ℕ) / 2 := by
  first
  | exact _root_.halfSqInfDistRemainderBound
  | exact _root_.halfSqInfDistRemainderBound (x := x) (h := h)
  | solve | apply _root_.halfSqInfDistRemainderBound <;> assumption
  | solve | symm; apply _root_.halfSqInfDistRemainderBound <;> assumption

#print axioms recovered_11

theorem recovered_12 (x : E) :
    HasGradientAt (fun y ↦ (infDist y C) ^ 2 / 2) (x - P x) x := by
  first
  | exact _root_.hasGradientAt_half_sq_infDist
  | exact _root_.hasGradientAt_half_sq_infDist (x := x)
  | solve | apply _root_.hasGradientAt_half_sq_infDist <;> assumption
  | solve | symm; apply _root_.hasGradientAt_half_sq_infDist <;> assumption

#print axioms recovered_12

theorem recovered_13 (x : E) :
    gradient (fun y ↦ (infDist y C) ^ 2 / 2) x = x - P x := by
  first
  | exact _root_.gradient_half_sq_infDist_eq_sub_metricProjection
  | exact _root_.gradient_half_sq_infDist_eq_sub_metricProjection (x := x)
  | solve | apply _root_.gradient_half_sq_infDist_eq_sub_metricProjection <;> assumption
  | solve | symm; apply _root_.gradient_half_sq_infDist_eq_sub_metricProjection <;> assumption

#print axioms recovered_13
end Gradient

end Projection

section PointProjectionFacts

variable [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

local notation "P" => projectionPoint C hC_nonempty hC_closed hC_convex

                                                                                             
                                     
                                                                                  

theorem recovered_14 (x : E) :
    Pp[C, hC_nonempty, hC_closed, hC_convex] x ∈ C := by
  first
  | exact _root_.projectionPoint_mem
  | exact _root_.projectionPoint_mem (x := x)
  | solve | apply _root_.projectionPoint_mem <;> assumption
  | solve | symm; apply _root_.projectionPoint_mem <;> assumption

#print axioms recovered_14

theorem recovered_15 {y : E} (hy : y ∈ C) :
    Pp[C, hC_nonempty, hC_closed, hC_convex] y = y := by
  first
  | exact _root_.projectionPoint_eq_self_of_mem
  | exact _root_.projectionPoint_eq_self_of_mem (y := y) (hy := hy)
  | solve | apply _root_.projectionPoint_eq_self_of_mem <;> assumption
  | solve | symm; apply _root_.projectionPoint_eq_self_of_mem <;> assumption

#print axioms recovered_15

theorem recovered_16 {y : E} (hy : y ∈ C) :
    metricProjection C hC_nonempty hC_closed hC_convex y = ⟨y, hy⟩ := by
  first
  | exact _root_.metricProjection_eq_self_of_mem
  | exact _root_.metricProjection_eq_self_of_mem (y := y) (hy := hy)
  | solve | apply _root_.metricProjection_eq_self_of_mem <;> assumption
  | solve | symm; apply _root_.metricProjection_eq_self_of_mem <;> assumption

#print axioms recovered_16

theorem recovered_17 (x : E) :
    IsMinOn (fun y ↦ ‖y - x‖ ^ (2 : ℕ) / 2) C
      (Pp[C, hC_nonempty, hC_closed, hC_convex] x) := by
  first
  | exact _root_.projectionPoint_isMinOn
  | exact _root_.projectionPoint_isMinOn (x := x)
  | solve | apply _root_.projectionPoint_isMinOn <;> assumption
  | solve | symm; apply _root_.projectionPoint_isMinOn <;> assumption

#print axioms recovered_17

theorem recovered_18 (x : E) {y : E} (hy : y ∈ C)
    (hmin : IsMinOn (fun z ↦ ‖z - x‖ ^ (2 : ℕ) / 2) C y) :
    y = Pp[C, hC_nonempty, hC_closed, hC_convex] x := by
  first
  | exact _root_.eq_projectionPoint_of_mem_isMinOn
  | exact _root_.eq_projectionPoint_of_mem_isMinOn (x := x) (y := y) (hy := hy) (hmin := hmin)
  | solve | apply _root_.eq_projectionPoint_of_mem_isMinOn <;> assumption
  | solve | symm; apply _root_.eq_projectionPoint_of_mem_isMinOn <;> assumption

#print axioms recovered_18
end PointProjectionFacts

end



end Recovery_F_125c1fcd9d49991396e97826
