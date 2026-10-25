import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_22
import ReasLib.Analysis.Normed.Average
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_394ad2f34345d716bf74c43a



                                                                               

universe u v

open scoped BigOperators

noncomputable section

section

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]

                                                                                                 
                                                                                                 
                                                                                             
                                                                                
                                                                                                
                                                                                           
                                                                                               
                                                   

                                                                           
                                                                                       
                

def recovered_0 (γ : ℕ → ℝ) (g : ℕ → G) (k n : ℕ) : ℝ :=
  (γ n / ‖g n‖) /
    Finset.sum (Finset.Icc (k / 2) k) fun j ↦ γ j / ‖g j‖

                                                                                          
                                                                                                
                                                                                     
                                                                                        
                                         

example : @recovered_0 = (by first | exact @_root_.partial_averaging_weight | (apply _root_.partial_averaging_weight <;> assumption) | (intros; apply _root_.partial_averaging_weight <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    (γ : ℕ → ℝ) (g : ℕ → G) (k n : ℕ) :
    partial_averaging_weight γ g k n =
      (γ n / ‖g n‖) / Finset.sum (Finset.Icc (k / 2) k) (fun j ↦ γ j / ‖g j‖) := by
  first
  | exact _root_.partial_averaging_weight_eq
  | exact _root_.partial_averaging_weight_eq (γ := γ) (g := g) (k := k) (n := n)
  | solve | apply _root_.partial_averaging_weight_eq <;> assumption
  | solve | symm; apply _root_.partial_averaging_weight_eq <;> assumption

#print axioms recovered_1

def recovered_2 (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) : ℕ → E :=
  fun k ↦
    Finset.sum (Finset.Icc (k / 2) k) fun n ↦ partial_averaging_weight γ g k n • x n

                                                                                             
                                                                                      
                                                                                                  
                                                 

example : @recovered_2 = (by first | exact @_root_.partial_averaging_sequence | (apply _root_.partial_averaging_sequence <;> assumption) | (intros; apply _root_.partial_averaging_sequence <;> assumption)) := rfl
#print axioms recovered_2

theorem recovered_3
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) :
    partial_averaging_sequence x γ g k =
      Finset.sum (Finset.Icc (k / 2) k) fun n ↦ partial_averaging_weight γ g k n • x n := by
  first
  | exact _root_.partial_averaging_sequence_apply
  | exact _root_.partial_averaging_sequence_apply (x := x) (γ := γ) (g := g) (k := k)
  | solve | apply _root_.partial_averaging_sequence_apply <;> assumption
  | solve | symm; apply _root_.partial_averaging_sequence_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_394ad2f34345d716bf74c43a
