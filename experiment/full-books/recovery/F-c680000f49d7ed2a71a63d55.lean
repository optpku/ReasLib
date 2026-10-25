import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_11
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_53
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c680000f49d7ed2a71a63d55






                                                                               

noncomputable section

open InnerProductSpace (toDualMap)

universe u

section IndicatorScalar

variable {α : Type u}

                                                                                            

theorem recovered_0 (C : Set α) {t : ℝ} (ht : 0 < t) :
    (((t : EReal) • δ_ C) : α → EReal) = δ_ C := by
  first
  | exact _root_.smul_extendedIndicator_eq_of_pos
  | exact _root_.smul_extendedIndicator_eq_of_pos (C := C) (t := t) (ht := ht)
  | solve | apply _root_.smul_extendedIndicator_eq_of_pos <;> assumption
  | solve | symm; apply _root_.smul_extendedIndicator_eq_of_pos <;> assumption

#print axioms recovered_0
end IndicatorScalar

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "ω₂" => (fun z : E ↦ (((‖z‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)))

                                                                                              
                                                                           
                                                                                            
                                                               
                                                                                                 
                                                                                                 
                                                                                            
                                         

                                                                                         
                                                                                                 
                    
                                                                                          
                                                                                             
                                                      

theorem recovered_1
    (xk gradf x : E) (t : ℝ) :
    mirror_c_problem_functional ω₂ xk (toDualMap ℝ E gradf) t x =
      inner ℝ (t • gradf - xk) x := by
  first
  | exact _root_.mirror_c_problem_functional_half_squared_norm_apply
  | exact _root_.mirror_c_problem_functional_half_squared_norm_apply (xk := xk) (gradf := gradf) (x := x) (t := t)
  | solve | apply _root_.mirror_c_problem_functional_half_squared_norm_apply <;> assumption
  | solve | symm; apply _root_.mirror_c_problem_functional_half_squared_norm_apply <;> assumption

#print axioms recovered_1

theorem recovered_2
    (g : E → EReal) (xk gradf x : E) (t : ℝ) :
    mirror_c_update_objective g ω₂ xk (toDualMap ℝ E gradf) t x =
      proximal_objective ((t : EReal) • g) (xk - t • gradf) x -
        (((‖xk - t • gradf‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)) := by
  first
  | exact _root_.mirror_c_update_objective_half_squared_norm_apply
  | exact _root_.mirror_c_update_objective_half_squared_norm_apply (g := g) (xk := xk) (gradf := gradf) (x := x) (t := t)
  | solve | apply _root_.mirror_c_update_objective_half_squared_norm_apply <;> assumption
  | solve | symm; apply _root_.mirror_c_update_objective_half_squared_norm_apply <;> assumption

#print axioms recovered_2

theorem recovered_3
    (g : E → EReal) (xk gradf xNext : E) (t : ℝ) :
    IsMinOn (mirror_c_update_objective g ω₂ xk (toDualMap ℝ E gradf) t) Set.univ xNext ↔
      xNext ∈ prox[((t : EReal) • g)] (xk - t • gradf) := by
  first
  | exact _root_.isMinOn_mirror_c_half_squared_norm_update_iff_mem_scaled_prox
  | exact _root_.isMinOn_mirror_c_half_squared_norm_update_iff_mem_scaled_prox (g := g) (xk := xk) (gradf := gradf) (xNext := xNext) (t := t)
  | solve | apply _root_.isMinOn_mirror_c_half_squared_norm_update_iff_mem_scaled_prox <;> assumption
  | solve | symm; apply _root_.isMinOn_mirror_c_half_squared_norm_update_iff_mem_scaled_prox <;> assumption

#print axioms recovered_3
section Indicator

variable [CompleteSpace E]

                                                                                           
                                                                                       
                                                
                                                                                          
                                             

theorem recovered_4
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    {t : ℝ} (ht : 0 < t) (x : E) :
    prox[((t : EReal) • δ_ C)] x = {Pp[C, hC_nonempty, hC_closed, hC_convex] x} := by
  first
  | exact _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection_of_pos
  | exact _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection_of_pos (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (t := t) (ht := ht) (x := x)
  | solve | apply _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection_of_pos <;> assumption
  | solve | symm; apply _root_.prox_scaledExtendedIndicator_eq_singleton_metricProjection_of_pos <;> assumption

#print axioms recovered_4

theorem recovered_5
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (xk gradf xNext : E) {t : ℝ} (ht : 0 < t) :
    IsMinOn
        (mirror_c_update_objective (δ_ C) ω₂ xk (toDualMap ℝ E gradf) t)
        Set.univ xNext ↔
      xNext = Pp[C, hC_nonempty, hC_closed, hC_convex] (xk - t • gradf) := by
  first
  | exact _root_.isMinOn_mirror_c_half_squared_norm_indicator_update_iff_eq_projection
  | exact _root_.isMinOn_mirror_c_half_squared_norm_indicator_update_iff_eq_projection (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (xk := xk) (gradf := gradf) (xNext := xNext) (t := t) (ht := ht)
  | solve | apply _root_.isMinOn_mirror_c_half_squared_norm_indicator_update_iff_eq_projection <;> assumption
  | solve | symm; apply _root_.isMinOn_mirror_c_half_squared_norm_indicator_update_iff_eq_projection <;> assumption

#print axioms recovered_5
end Indicator

end


end


end Recovery_F_c680000f49d7ed2a71a63d55
