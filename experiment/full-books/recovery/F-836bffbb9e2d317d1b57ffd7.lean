import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_29
import ReasLib.Analysis.Matrix.Symmetric
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_836bffbb9e2d317d1b57ffd7



                                                                               

open scoped BigOperators Matrix
open Matrix

noncomputable section

section

variable {n : ℕ}

                                                                                               
                                                                                                
                                  

abbrev recovered_0 (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

                                                                                           
                                                                                                   
#check (symmetricMatrices n : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

                                                                                             
                                                                    
                                                                                        

example : @recovered_0 = (by first | exact @_root_.symmetricMatrices | (apply _root_.symmetricMatrices <;> assumption) | (intros; apply _root_.symmetricMatrices <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1 {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ symmetricMatrices n ↔ Aᵀ = A := by
  first
  | exact _root_.mem_symmetricMatrices_iff
  | exact _root_.mem_symmetricMatrices_iff (A := A)
  | solve | apply _root_.mem_symmetricMatrices_iff <;> assumption
  | solve | symm; apply _root_.mem_symmetricMatrices_iff <;> assumption

#print axioms recovered_1

theorem recovered_2
    (A B : symmetricMatrices n) :
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j := by
  first
  | exact _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices
  | exact _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices (A := A) (B := B)
  | solve | apply _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices <;> assumption
  | solve | symm; apply _root_.matrixDotProduct_eq_sum_mul_symmetricMatrices <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_836bffbb9e2d317d1b57ffd7
