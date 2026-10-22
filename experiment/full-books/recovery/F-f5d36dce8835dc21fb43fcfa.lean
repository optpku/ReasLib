import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Optimization.AlternatingMinimization
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5d36dce8835dc21fb43fcfa




                                                                               

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

                                                                                                  
                                                                                         
                                                                                          
                                                                 

                                                                               
                                                                 
                                                    
                                                                                                
                         

                                                                                                  
                                                                                           
                                                                  

                                                                                                 
                                                                                            
                                                                                 

def recovered_0
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) : (j : Fin p) → Ei j :=
  fun j ↦ if j.1 < i.1 then xNext j else Function.update xk i xi j

                                                                                               
                                                                                                 
                       
                                                                                                   
              

example : @recovered_0 = (by first | exact @_root_.alternating_minimization_partial_state | (apply _root_.alternating_minimization_partial_state <;> assumption) | (intros; apply _root_.alternating_minimization_partial_state <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xNext i xi i = xi := by
  first
  | exact _root_.alternating_minimization_partial_state_apply_self
  | exact _root_.alternating_minimization_partial_state_apply_self (xk := xk) (xNext := xNext) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_partial_state_apply_self <;> assumption
  | solve | symm; apply _root_.alternating_minimization_partial_state_apply_self <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_partial_state xk xk i xi = Function.update xk i xi := by
  first
  | exact _root_.alternating_minimization_partial_state_base
  | exact _root_.alternating_minimization_partial_state_base (xk := xk) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_partial_state_base <;> assumption
  | solve | symm; apply _root_.alternating_minimization_partial_state_base <;> assumption

#print axioms recovered_2

def recovered_3
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) : Ei i → EReal :=
  fun xi ↦ F (alternating_minimization_partial_state xk xNext i xi)

                                                                                                 
                                                                      
                                                                                             
                                   

example : @recovered_3 = (by first | exact @_root_.alternating_minimization_block_objective | (apply _root_.alternating_minimization_block_objective <;> assumption) | (intros; apply _root_.alternating_minimization_block_objective <;> assumption)) := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xNext i xi =
      F (alternating_minimization_partial_state xk xNext i xi) := by
  first
  | exact _root_.alternating_minimization_block_objective_apply
  | exact _root_.alternating_minimization_block_objective_apply (F := F) (xk := xk) (xNext := xNext) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_block_objective_apply <;> assumption
  | solve | symm; apply _root_.alternating_minimization_block_objective_apply <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (F : ((i : Fin p) → Ei i) → EReal) (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_block_objective F xk xk i xi = F (Function.update xk i xi) := by
  first
  | exact _root_.alternating_minimization_block_objective_base_apply
  | exact _root_.alternating_minimization_block_objective_base_apply (F := F) (xk := xk) (i := i) (xi := xi)
  | solve | apply _root_.alternating_minimization_block_objective_base_apply <;> assumption
  | solve | symm; apply _root_.alternating_minimization_block_objective_base_apply <;> assumption

#print axioms recovered_5


instance recovered_7
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    [h : is_alternating_minimization_trajectory F x] :
    Fact (x 0 ∈ effective_domain F) where
  out := h.zero_mem_effective_domain

                                                                             
                                                
                                                                              

example : @recovered_7 = (by first | exact @_root_.alternating_minimization_trajectory_zero_fact | (apply _root_.alternating_minimization_trajectory_zero_fact <;> assumption) | (intros; apply _root_.alternating_minimization_trajectory_zero_fact <;> assumption)) := rfl
#print axioms recovered_7

@[simp] theorem recovered_8
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) :
    x 0 ∈ effective_domain F := by
  first
  | exact _root_.is_alternating_minimization_trajectory_zero
  | exact _root_.is_alternating_minimization_trajectory_zero (F := F) (x := x) (h := h)
  | solve | apply _root_.is_alternating_minimization_trajectory_zero <;> assumption
  | solve | symm; apply _root_.is_alternating_minimization_trajectory_zero <;> assumption

#print axioms recovered_8

theorem recovered_9
    {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i}
    (h : is_alternating_minimization_trajectory F x) (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
      Set.univ
      (x (k + 1) i) := by
  first
  | exact _root_.is_alternating_minimization_trajectory_step
  | exact _root_.is_alternating_minimization_trajectory_step (F := F) (x := x) (h := h) (k := k) (i := i)
  | solve | apply _root_.is_alternating_minimization_trajectory_step <;> assumption
  | solve | symm; apply _root_.is_alternating_minimization_trajectory_step <;> assumption

#print axioms recovered_9
end



end Recovery_F_f5d36dce8835dc21fb43fcfa
