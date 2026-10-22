import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_60
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_55
import ReasLib.Analysis.Optimization.LeastSquares
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6d9562a8b2190bae5fcd86ea




                                                                               

noncomputable section

recall composite_model_objective
recall composite_model_objective_apply

section

variable {m n p : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (D : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)

                                                                           

                                                                               
                                                                                               
                 
                                                                           
                                                                                                  
                                                                                              
                  

                                                                                           
                                                                                      
                                                                                    

                                                                                       

abbrev recovered_0 : X → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ)

                                                                    

example : @recovered_0 = (by first | exact @_root_.least_squares_loss | (apply _root_.least_squares_loss <;> assumption) | (intros; apply _root_.least_squares_loss <;> assumption)) := rfl
#print axioms recovered_0

abbrev recovered_1 : X → ℝ :=
  fun x ↦ ‖D.toEuclideanLin x‖₁

                                                                       

example : @recovered_1 = (by first | exact @_root_.analysis_l1_penalty | (apply _root_.analysis_l1_penalty <;> assumption) | (intros; apply _root_.analysis_l1_penalty <;> assumption)) := rfl
#print axioms recovered_1

abbrev recovered_2 (n : ℕ) (lam : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ lam * ‖x‖₁

                                                                                            
                                                                                                  
  
#check H[least_squares_loss A b, analysis_l1_penalty D, ambient_l1_regularizer n lam]


example : @recovered_2 = (by first | exact @_root_.ambient_l1_regularizer | (apply _root_.ambient_l1_regularizer <;> assumption) | (intros; apply _root_.ambient_l1_regularizer <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (x : X) :
    least_squares_loss A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ (2 : ℕ) := by
  first
  | exact _root_.least_squares_loss_apply
  | exact _root_.least_squares_loss_apply (x := x)
  | solve | apply _root_.least_squares_loss_apply <;> assumption
  | solve | symm; apply _root_.least_squares_loss_apply <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (x : X) :
    analysis_l1_penalty D x = ‖D.toEuclideanLin x‖₁ := by
  first
  | exact _root_.analysis_l1_penalty_apply
  | exact _root_.analysis_l1_penalty_apply (x := x)
  | solve | apply _root_.analysis_l1_penalty_apply <;> assumption
  | solve | symm; apply _root_.analysis_l1_penalty_apply <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (x : X) :
    ambient_l1_regularizer n lam x = lam * ‖x‖₁ := by
  first
  | exact _root_.ambient_l1_regularizer_apply
  | exact _root_.ambient_l1_regularizer_apply (x := x)
  | solve | apply _root_.ambient_l1_regularizer_apply <;> assumption
  | solve | symm; apply _root_.ambient_l1_regularizer_apply <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_6d9562a8b2190bae5fcd86ea
