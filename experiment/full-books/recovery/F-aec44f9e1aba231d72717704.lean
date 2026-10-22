import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import ReasLib.Analysis.Optimization.BasisPursuit
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aec44f9e1aba231d72717704





                                                                               

noncomputable section

attribute [local instance] Classical.propDecidable

universe u v

section

variable {ι : Type u} [Fintype ι]
variable {Y : Type v} [AddCommMonoid Y] [Module ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

                                                                                              
                                                                                          
                                                                        

                                                                                                 
                                                              
                                                                               
                                                                                                 
                                                                                     

                                                                                                 
                                                                                            
                           

                                                                                             
                                               

def recovered_0
    (A : X →ₗ[ℝ] Y) (b : Y) : X → EReal :=
  constrained_problem_objective (fun x ↦ ((‖x‖₁ : ℝ) : EReal))
    (A ⁻¹' ({b} : Set Y))

                                                                                               
                                         

example : @recovered_0 = (by first | exact @_root_.basis_pursuit_problem | (apply _root_.basis_pursuit_problem <;> assumption) | (intros; apply _root_.basis_pursuit_problem <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : X →ₗ[ℝ] Y) (b : Y) {x : X} (hx : A x = b) :
    basis_pursuit_problem A b x = ((‖x‖₁ : ℝ) : EReal) := by
  first
  | exact _root_.basis_pursuit_problem_of_eq
  | exact _root_.basis_pursuit_problem_of_eq (A := A) (b := b) (x := x) (hx := hx)
  | solve | apply _root_.basis_pursuit_problem_of_eq <;> assumption
  | solve | symm; apply _root_.basis_pursuit_problem_of_eq <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (A : X →ₗ[ℝ] Y) (b : Y) {x : X} (hx : A x ≠ b) :
    basis_pursuit_problem A b x = ⊤ := by
  first
  | exact _root_.basis_pursuit_problem_of_ne
  | exact _root_.basis_pursuit_problem_of_ne (A := A) (b := b) (x := x) (hx := hx)
  | solve | apply _root_.basis_pursuit_problem_of_ne <;> assumption
  | solve | symm; apply _root_.basis_pursuit_problem_of_ne <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (A : X →ₗ[ℝ] Y) (b : Y) (x : X) :
    basis_pursuit_problem A b x =
      if A x = b then ((‖x‖₁ : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.basis_pursuit_problem_apply
  | exact _root_.basis_pursuit_problem_apply (A := A) (b := b) (x := x)
  | solve | apply _root_.basis_pursuit_problem_apply <;> assumption
  | solve | symm; apply _root_.basis_pursuit_problem_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_aec44f9e1aba231d72717704
