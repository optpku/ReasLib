import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_37
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_26
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_923a7505b95ca266164244f3






                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                            
                                                                      
                                

                                                  

                                                      
                                                                                              
                                            
                                                                 
                                                                                           
                                              

                                                                                           
                                                                                                  
                                                                                                 
                                                                                   

                                                                                           
                                                                                 
                                                                                                
                                     

@[simp] theorem recovered_0 (x : E) (t : ℝ) :
    (x, t) ∈ realEpigraph (norm_penalty 1) ↔ ‖x‖ ≤ t := by
  first
  | exact _root_.LorentzCone.mem_iff
  | exact _root_.LorentzCone.mem_iff (x := x) (t := t)
  | solve | apply _root_.LorentzCone.mem_iff <;> assumption
  | solve | symm; apply _root_.LorentzCone.mem_iff <;> assumption

#print axioms recovered_0

theorem recovered_1
    (x : E) (s : ℝ) (hxs : ‖x‖ ≤ s) :
    P[realEpigraph (norm_penalty 1)] (x, s) = {(x, s)} := by
  first
  | exact _root_.LorentzCone.projection_eq_singleton_of_mem
  | exact _root_.LorentzCone.projection_eq_singleton_of_mem (x := x) (s := s) (hxs := hxs)
  | solve | apply _root_.LorentzCone.projection_eq_singleton_of_mem <;> assumption
  | solve | symm; apply _root_.LorentzCone.projection_eq_singleton_of_mem <;> assumption

#print axioms recovered_1
section

variable [InnerProductSpace ℝ E]

                                                                                                  
                                               

lemma recovered_2 :
    Convex ℝ (realEpigraph (norm_penalty 1 : E → EReal)) := by
  first
  | exact _root_.LorentzCone.convex
  | solve | apply _root_.LorentzCone.convex <;> assumption
  | solve | symm; apply _root_.LorentzCone.convex <;> assumption

#print axioms recovered_2

theorem recovered_3
    (x : E) (s : ℝ) (hzero : s < -‖x‖) :
    P[realEpigraph (norm_penalty 1)] (x, s) = {((0 : E), (0 : ℝ))} := by
  first
  | exact _root_.LorentzCone.projection_eq_singleton_of_neg_branch
  | exact _root_.LorentzCone.projection_eq_singleton_of_neg_branch (x := x) (s := s) (hzero := hzero)
  | solve | apply _root_.LorentzCone.projection_eq_singleton_of_neg_branch <;> assumption
  | solve | symm; apply _root_.LorentzCone.projection_eq_singleton_of_neg_branch <;> assumption

#print axioms recovered_3

theorem recovered_4
    (x : E) (s : ℝ) (hfeas : ¬ ‖x‖ ≤ s) (hzero : ¬ s < -‖x‖) :
    ((((‖x‖ + s) / (2 * ‖x‖)) • x), (‖x‖ + s) / 2) ∈ realEpigraph (norm_penalty 1) := by
  first
  | exact _root_.LorentzCone.active_branch_candidate_mem
  | exact _root_.LorentzCone.active_branch_candidate_mem (x := x) (s := s) (hfeas := hfeas) (hzero := hzero)
  | solve | apply _root_.LorentzCone.active_branch_candidate_mem <;> assumption
  | solve | symm; apply _root_.LorentzCone.active_branch_candidate_mem <;> assumption

#print axioms recovered_4

theorem recovered_5
    (x y : E) (s t : ℝ)
    (hy : (y, t) ∈ realEpigraph (norm_penalty 1)) :
    (‖x‖ - s) / 2 ≤ ‖(y, t) - (x, s)‖ := by
  first
  | exact _root_.LorentzCone.distance_lower_bound
  | exact _root_.LorentzCone.distance_lower_bound (x := x) (y := y) (s := s) (t := t) (hy := hy)
  | solve | apply _root_.LorentzCone.distance_lower_bound <;> assumption
  | solve | symm; apply _root_.LorentzCone.distance_lower_bound <;> assumption

#print axioms recovered_5

theorem recovered_6
    (x : E) (s : ℝ) (hfeas : ¬ ‖x‖ ≤ s) (hzero : ¬ s < -‖x‖) :
    ‖(x, s) - ((((‖x‖ + s) / (2 * ‖x‖)) • x), (‖x‖ + s) / 2)‖ = (‖x‖ - s) / 2 := by
  first
  | exact _root_.LorentzCone.active_branch_candidate_distance_eq_half_gap
  | exact _root_.LorentzCone.active_branch_candidate_distance_eq_half_gap (x := x) (s := s) (hfeas := hfeas) (hzero := hzero)
  | solve | apply _root_.LorentzCone.active_branch_candidate_distance_eq_half_gap <;> assumption
  | solve | symm; apply _root_.LorentzCone.active_branch_candidate_distance_eq_half_gap <;> assumption

#print axioms recovered_6

theorem recovered_7
    (x : E) (s : ℝ) (hfeas : ¬ ‖x‖ ≤ s) (hzero : ¬ s < -‖x‖) :
    P[realEpigraph (norm_penalty 1)] (x, s) =
      {((((‖x‖ + s) / (2 * ‖x‖)) • x), (‖x‖ + s) / 2)} := by
  first
  | exact _root_.LorentzCone.projection_eq_singleton_of_active_branch
  | exact _root_.LorentzCone.projection_eq_singleton_of_active_branch (x := x) (s := s) (hfeas := hfeas) (hzero := hzero)
  | solve | apply _root_.LorentzCone.projection_eq_singleton_of_active_branch <;> assumption
  | solve | symm; apply _root_.LorentzCone.projection_eq_singleton_of_active_branch <;> assumption

#print axioms recovered_7

theorem recovered_8
    (x : E) (s : ℝ) :
    P[realEpigraph (norm_penalty 1)] (x, s) =
      {if hfeas : ‖x‖ ≤ s then
        (x, s)
      else if hzero : s < -‖x‖ then
        (0, 0)
      else
        ((((‖x‖ + s) / (2 * ‖x‖)) • x), (‖x‖ + s) / 2)} := by
  first
  | exact _root_.LorentzCone.projection_eq_singleton_piecewise
  | exact _root_.LorentzCone.projection_eq_singleton_piecewise (x := x) (s := s)
  | solve | apply _root_.LorentzCone.projection_eq_singleton_piecewise <;> assumption
  | solve | symm; apply _root_.LorentzCone.projection_eq_singleton_piecewise <;> assumption

#print axioms recovered_8
end

end


end


end Recovery_F_923a7505b95ca266164244f3
