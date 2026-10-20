import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_6
import ReasLib.LinearAlgebra.Matrix.Representation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3862ef5c9b1041492902cbf6



                                                                               

open scoped Matrix

section

variable {m n k : ℕ}

                                                                                             
                                                                                                  
                                                                                               
                                                                                                   
                                                                                          
                                                

theorem recovered_0
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] (Fin k → ℝ)) :
    ∃ A : Fin k → Matrix (Fin m) (Fin n) ℝ,
      ∀ X, 𝒜 X = fun r ↦ Matrix.trace ((A r)ᵀ * X) := by
  first
  | exact _root_.exists_matrix_trace_representation
  | exact _root_.exists_matrix_trace_representation (𝒜 := 𝒜)
  | solve | apply _root_.exists_matrix_trace_representation <;> assumption
  | solve | symm; apply _root_.exists_matrix_trace_representation <;> assumption

#print axioms recovered_0
end



end Recovery_F_3862ef5c9b1041492902cbf6
