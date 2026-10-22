import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1
import ReasLib.Analysis.Optimization.Denoising
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_744185e5931c07db2ad6aafd




                                                                               

universe u v

noncomputable section

section

variable {E : Type u}
variable [NormedAddCommGroup E]

                                                                                             
                                                                                          

                                                                      
                                                                                                  
                                                                                                 
                                                                            
                                                                                                  
                                                                                                  

                                                                                            
                                                                                                
                                                                                                 
                                                                                

                                                                                         

def recovered_0 (d : E) : E → EReal :=
  fun x ↦ ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal)

                                                                                               
                                           
                                                                             

example : @recovered_0 = (by first | exact @_root_.denoising_data_fidelity | (apply _root_.denoising_data_fidelity <;> assumption) | (intros; apply _root_.denoising_data_fidelity <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (d x : E) :
    denoising_data_fidelity d x = ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) := by
  first
  | exact _root_.denoising_data_fidelity_apply
  | exact _root_.denoising_data_fidelity_apply (d := d) (x := x)
  | solve | apply _root_.denoising_data_fidelity_apply <;> assumption
  | solve | symm; apply _root_.denoising_data_fidelity_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E]

                                                                                             
                                                                                             
                                                                
                                                       
                                                                                                
                                                                    
recall composite_model_objective
recall composite_model_objective_apply
recall dual_based_proximal_gradient_primal_optimal_value_eq_sInf

                                                                                              
                                                                              

abbrev recovered_2
    (d : E) (R : Y → EReal) (A : E → Y) : E → EReal :=
  composite_model_objective (denoising_data_fidelity d) (R ∘ A)

                                                                                                  
                                                    
                                                                                             

example : @recovered_2 = (by first | exact @_root_.denoising_problem_objective | (apply _root_.denoising_problem_objective <;> assumption) | (intros; apply _root_.denoising_problem_objective <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (d : E) (R : Y → EReal) (A : E → Y) (x : E) :
    denoising_problem_objective d R A x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + R (A x) := by
  first
  | exact _root_.denoising_problem_objective_apply
  | exact _root_.denoising_problem_objective_apply (d := d) (R := R) (A := A) (x := x)
  | solve | apply _root_.denoising_problem_objective_apply <;> assumption
  | solve | symm; apply _root_.denoising_problem_objective_apply <;> assumption

#print axioms recovered_3

abbrev recovered_4
    (d : E) (R : Y → EReal) (A : E → Y) : EReal :=
  dual_based_proximal_gradient_primal_optimal_value (denoising_data_fidelity d) R A

                                                                                               
                                                                 
                                                                                               
          

example : @recovered_4 = (by first | exact @_root_.denoising_problem_optimal_value | (apply _root_.denoising_problem_optimal_value <;> assumption) | (intros; apply _root_.denoising_problem_optimal_value <;> assumption)) := rfl
#print axioms recovered_4

theorem recovered_5
    (d : E) (R : Y → EReal) (A : E → Y) :
    denoising_problem_optimal_value d R A =
      sInf (Set.range (denoising_problem_objective d R A)) := by
  first
  | exact _root_.denoising_problem_optimal_value_eq_sInf
  | exact _root_.denoising_problem_optimal_value_eq_sInf (d := d) (R := R) (A := A)
  | solve | apply _root_.denoising_problem_optimal_value_eq_sInf <;> assumption
  | solve | symm; apply _root_.denoising_problem_optimal_value_eq_sInf <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_744185e5931c07db2ad6aafd
