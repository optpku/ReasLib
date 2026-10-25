import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_24
import ReasLib.Analysis.Optimization.FeasibleSet
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c8c426613a54f1fee8ff688a



                                                                               

open Matrix

section

variable {m n : ℕ}

                                                                                               
                                                                                            
                                                                                               
                                                                                           

                                                                                          
                                                                                              

def recovered_0
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n)}

                                                                                        
                                                                                       
                              
                                                                                          
                                           

example : @recovered_0 = (by first | exact @_root_.simplex_linear_program_feasible_set | (apply _root_.simplex_linear_program_feasible_set <;> assumption) | (intros; apply _root_.simplex_linear_program_feasible_set <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ↔
      A *ᵥ x ≤ b ∧ x ∈ stdSimplex ℝ (Fin n) := by
  first
  | exact _root_.mem_simplex_linear_program_feasible_set
  | exact _root_.mem_simplex_linear_program_feasible_set (A := A) (b := b) (x := x)
  | solve | apply _root_.mem_simplex_linear_program_feasible_set <;> assumption
  | solve | symm; apply _root_.mem_simplex_linear_program_feasible_set <;> assumption

#print axioms recovered_1

theorem recovered_2
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ simplex_linear_program_feasible_set A b ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y) (simplex_linear_program_feasible_set A b) x ↔
      A *ᵥ x ≤ b ∧
        x ∈ stdSimplex ℝ (Fin n) ∧
        ∀ y, A *ᵥ y ≤ b → y ∈ stdSimplex ℝ (Fin n) → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  first
  | exact _root_.isMinOn_simplex_linear_program_feasible_set_iff
  | exact _root_.isMinOn_simplex_linear_program_feasible_set_iff (c := c) (A := A) (b := b) (x := x)
  | solve | apply _root_.isMinOn_simplex_linear_program_feasible_set_iff <;> assumption
  | solve | symm; apply _root_.isMinOn_simplex_linear_program_feasible_set_iff <;> assumption

#print axioms recovered_2
end



end Recovery_F_c8c426613a54f1fee8ff688a
