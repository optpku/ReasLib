import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_44
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e2334ab931dac2a4f801cb99



                                                                               

universe u v

                                                                                                  
                                                                                       
recall LinearMap.adjoint

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                   
                  
                                                                                

theorem recovered_0 (A : V →ₗ[ℝ] E) (x : V) (y : E) :
    inner ℝ y (A x) = inner ℝ (A.adjoint y) x := by
  first
  | exact _root_.LinearMap.adjoint_inner_left
  | exact _root_.LinearMap.adjoint_inner_left (A := A) (x := x) (y := y)
  | solve | apply _root_.LinearMap.adjoint_inner_left <;> assumption
  | solve | symm; apply _root_.LinearMap.adjoint_inner_left <;> assumption

#print axioms recovered_0
end

section

variable {m n : ℕ}

                                                                                                 
                                           
                                                                                              
                    

theorem recovered_1 (A : Matrix (Fin m) (Fin n) ℝ) :
    A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
  first
  | exact _root_.matrix_transpose_toEuclideanLin_eq_adjoint
  | exact _root_.matrix_transpose_toEuclideanLin_eq_adjoint (A := A)
  | solve | apply _root_.matrix_transpose_toEuclideanLin_eq_adjoint <;> assumption
  | solve | symm; apply _root_.matrix_transpose_toEuclideanLin_eq_adjoint <;> assumption

#print axioms recovered_1
end



end Recovery_F_e2334ab931dac2a4f801cb99
