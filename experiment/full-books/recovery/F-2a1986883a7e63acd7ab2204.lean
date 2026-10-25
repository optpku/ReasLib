import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
import ReasLib.Analysis.Matrix.SingularValues
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2a1986883a7e63acd7ab2204



                                                                               

open Matrix

noncomputable section

section

variable {m n : ℕ}

                                                                                            
                                                                         
                                                                                                 
                                                                                          

                                                                                              
                                                                                                

noncomputable def recovered_0 (X : Matrix (Fin m) (Fin n) ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ X.toEuclideanLin.singularValues i

                                                                                                 
                                                                                              
                                                                                          
                                          

example : @recovered_0 = (by first | exact @_root_.singular_value_function | (apply _root_.singular_value_function <;> assumption) | (intros; apply _root_.singular_value_function <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    singular_value_function X i = X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.singular_value_function_apply
  | exact _root_.singular_value_function_apply (X := X) (i := i)
  | solve | apply _root_.singular_value_function_apply <;> assumption
  | solve | symm; apply _root_.singular_value_function_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (singular_value_function X) := by
  first
  | exact _root_.singular_value_function_antitone
  | exact _root_.singular_value_function_antitone (X := X)
  | solve | apply _root_.singular_value_function_antitone <;> assumption
  | solve | symm; apply _root_.singular_value_function_antitone <;> assumption

#print axioms recovered_2

theorem recovered_3 (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    0 ≤ singular_value_function X i := by
  first
  | exact _root_.singular_value_function_nonneg
  | exact _root_.singular_value_function_nonneg (X := X) (i := i)
  | solve | apply _root_.singular_value_function_nonneg <;> assumption
  | solve | symm; apply _root_.singular_value_function_nonneg <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_2a1986883a7e63acd7ab2204
