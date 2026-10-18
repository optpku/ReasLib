import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Proposition_14_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_16c9eb6f87c62946205d52ee






                                                                               

noncomputable section

                                                                                                  
                                                                                                
                                     
                                                      
                                                  
                                                                     
                                                           
                                                       
                                                                        
                                                                                   
                                                                          
                                                                 

                                                                                                
                                                                                                
                                                                                                 
                                                                       
                                                                                                 
                                                                    

local notation "F" => alternating_minimization_failure_ii_objective.toEReal
local notation "g₀" => (0 : ℝ → EReal)
local notation "F₂" =>
  two_block_alternating_minimization_objective_blocks
    F
    g₀
    g₀

                                                                                                 
          

lemma recovered_0
    (x : ℝ × ℝ) :
    alternating_minimization_failure_ii_objective x = 0 ↔ x = 0 := by
  first
  | exact _root_.alternating_minimization_failure_ii_objective_eq_zero_iff
  | exact _root_.alternating_minimization_failure_ii_objective_eq_zero_iff (x := x)
  | solve | apply _root_.alternating_minimization_failure_ii_objective_eq_zero_iff <;> assumption

#print axioms recovered_0

lemma recovered_1
    (α : ℝ) :
    alternating_minimization_failure_ii_objective (-4 * α, 3 * α) = 10 * |α| := by
  first
  | exact _root_.alternating_minimization_counterexample_line_value
  | exact _root_.alternating_minimization_counterexample_line_value (α := α)
  | solve | apply _root_.alternating_minimization_counterexample_line_value <;> assumption

#print axioms recovered_1

lemma recovered_2
    (α y : ℝ) :
    10 * |α| ≤ alternating_minimization_failure_ii_objective (y, 3 * α) := by
  first
  | exact _root_.alternating_minimization_counterexample_x1_section_lower_bound
  | exact _root_.alternating_minimization_counterexample_x1_section_lower_bound (α := α) (y := y)
  | solve | apply _root_.alternating_minimization_counterexample_x1_section_lower_bound <;> assumption

#print axioms recovered_2

lemma recovered_3
    (α y : ℝ) :
    10 * |α| ≤ alternating_minimization_failure_ii_objective (-4 * α, y) := by
  first
  | exact _root_.alternating_minimization_counterexample_x2_section_lower_bound
  | exact _root_.alternating_minimization_counterexample_x2_section_lower_bound (α := α) (y := y)
  | solve | apply _root_.alternating_minimization_counterexample_x2_section_lower_bound <;> assumption

#print axioms recovered_3

theorem recovered_4
    (x : ℝ × ℝ) :
    IsMinOn F Set.univ x ↔ x = 0 := by
  first
  | exact _root_.alternating_minimization_counterexample_unique_minimizer
  | exact _root_.alternating_minimization_counterexample_unique_minimizer (x := x)
  | solve | apply _root_.alternating_minimization_counterexample_unique_minimizer <;> assumption

#print axioms recovered_4

theorem recovered_5
    (α : ℝ) :
    is_coordinatewise_minimum F₂ (two_block_alternating_minimization_state (-4 * α) (3 * α)) := by
  first
  | exact _root_.alternating_minimization_counterexample_is_coordinatewise_minimum
  | exact _root_.alternating_minimization_counterexample_is_coordinatewise_minimum (α := α)
  | solve | apply _root_.alternating_minimization_counterexample_is_coordinatewise_minimum <;> assumption

#print axioms recovered_5

theorem recovered_6
    (α : ℝ) :
    (-4 * α, 3 * α) ∈ effective_domain F := by
  first
  | exact _root_.alternating_minimization_counterexample_line_mem_effective_domain
  | exact _root_.alternating_minimization_counterexample_line_mem_effective_domain (α := α)
  | solve | apply _root_.alternating_minimization_counterexample_line_mem_effective_domain <;> assumption

#print axioms recovered_6

theorem recovered_7
    (α : ℝ) :
    IsMinOn (two_block_alternating_minimization_x1_objective F g₀ g₀ (3 * α)) Set.univ
      (-4 * α) ∧
      IsMinOn (two_block_alternating_minimization_x2_objective F g₀ g₀ (-4 * α)) Set.univ
        (3 * α) := by
  first
  | exact _root_.alternating_minimization_counterexample_sections_isMinOn
  | exact _root_.alternating_minimization_counterexample_sections_isMinOn (α := α)
  | solve | apply _root_.alternating_minimization_counterexample_sections_isMinOn <;> assumption

#print axioms recovered_7

theorem recovered_8
    (α : ℝ) :
    IsMinOn (two_block_alternating_minimization_x1_objective F g₀ g₀ (3 * α)) Set.univ
      (-4 * α) := by
  first
  | exact _root_.alternating_minimization_counterexample_x1_section_isMinOn
  | exact _root_.alternating_minimization_counterexample_x1_section_isMinOn (α := α)
  | solve | apply _root_.alternating_minimization_counterexample_x1_section_isMinOn <;> assumption

#print axioms recovered_8

theorem recovered_9
    (α : ℝ) :
    IsMinOn (two_block_alternating_minimization_x2_objective F g₀ g₀ (-4 * α)) Set.univ
      (3 * α) := by
  first
  | exact _root_.alternating_minimization_counterexample_x2_section_isMinOn
  | exact _root_.alternating_minimization_counterexample_x2_section_isMinOn (α := α)
  | solve | apply _root_.alternating_minimization_counterexample_x2_section_isMinOn <;> assumption

#print axioms recovered_9


end


end Recovery_F_16c9eb6f87c62946205d52ee
