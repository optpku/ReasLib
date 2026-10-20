import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_21
import ReasLib.Analysis.Normed.Average
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b4050c46f98f8bb96e9c1827



                                                                               

universe u v

open scoped BigOperators

noncomputable section

section

variable {E : Type u} {G : Type v}
variable [AddCommMonoid E] [Module ℝ E] [Norm G]

                                                                                              
                                                                                            
                                                                                            
                                                                                  
                                                                                             
                                                                                               
                                                                                                 
                                    

                                                                                               
                                      

def recovered_0 (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) (n : Fin (k + 1)) : ℝ :=
  (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖

                                                                                                 
                                                               
                                                                                  
                                                                                    

example : @recovered_0 = (by first | exact @_root_.full_averaging_weight | (apply _root_.full_averaging_weight <;> assumption) | (intros; apply _root_.full_averaging_weight <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) (n : Fin (k + 1)) :
    full_averaging_weight γ g k n =
      (γ n / ‖g n‖) / ∑ j : Fin (k + 1), γ j / ‖g j‖ := by
  first
  | exact _root_.full_averaging_weight_eq
  | exact _root_.full_averaging_weight_eq (γ := γ) (g := g) (k := k) (n := n)
  | solve | apply _root_.full_averaging_weight_eq <;> assumption
  | solve | symm; apply _root_.full_averaging_weight_eq <;> assumption

#print axioms recovered_1

def recovered_2 (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) : ℕ → E :=
  fun k ↦ ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n

                                                                                                 
                                                                                              
                                                                                             
                                          

example : @recovered_2 = (by first | exact @_root_.full_averaging_sequence | (apply _root_.full_averaging_sequence <;> assumption) | (intros; apply _root_.full_averaging_sequence <;> assumption)) := rfl
#print axioms recovered_2

theorem recovered_3
    (x : ℕ → E) (γ : ℕ → ℝ) (g : ℕ → G) (k : ℕ) :
    full_averaging_sequence x γ g k =
      ∑ n : Fin (k + 1), full_averaging_weight γ g k n • x n := by
  first
  | exact _root_.full_averaging_sequence_apply
  | exact _root_.full_averaging_sequence_apply (x := x) (γ := γ) (g := g) (k := k)
  | solve | apply _root_.full_averaging_sequence_apply <;> assumption
  | solve | symm; apply _root_.full_averaging_sequence_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_b4050c46f98f8bb96e9c1827
