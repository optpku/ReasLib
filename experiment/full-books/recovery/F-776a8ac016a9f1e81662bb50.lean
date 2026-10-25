import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_32
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_776a8ac016a9f1e81662bb50



                                                                               

universe u v

                                                                                                
                                                                                                         
recall Matrix.orthogonalGroup

                                                                                                       
                                                             
                                                                                              
                      

theorem recovered_0
    {n : Type u} [Fintype n] [DecidableEq n] {R : Type v} [CommRing R] {A : Matrix n n R} :
    A ∈ Matrix.orthogonalGroup n R ↔
      A * A.transpose = 1 ∧ A.transpose * A = 1 := by
  first
  | exact _root_.Matrix.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one
  | exact _root_.Matrix.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one (n := n) (R := R) (A := A)
  | solve | apply _root_.Matrix.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one <;> assumption
  | solve | symm; apply _root_.Matrix.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one <;> assumption

#print axioms recovered_0



end Recovery_F_776a8ac016a9f1e81662bb50
