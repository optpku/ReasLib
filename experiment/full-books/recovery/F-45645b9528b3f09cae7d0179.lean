import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Spectrum
import ReasLib.Analysis.InnerProductSpace.Positive
import ReasLib.Analysis.InnerProductSpace.SingularValues
import ReasLib.Analysis.Matrix.SingularValues
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_45645b9528b3f09cae7d0179





                                                                               

noncomputable section

open scoped Matrix.Norms.L2Operator

section

variable {m n : ℕ}


theorem recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.transpose * A).IsHermitian := by
  first
  | exact _root_.Matrix.isHermitian_conjTranspose_mul_self
  | exact _root_.Matrix.isHermitian_conjTranspose_mul_self (A := A)
  | solve | apply _root_.Matrix.isHermitian_conjTranspose_mul_self <;> assumption
  | solve | symm; apply _root_.Matrix.isHermitian_conjTranspose_mul_self <;> assumption

#print axioms recovered_0

noncomputable def recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (recovered_0 A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

                                                                                             
                                        

example : @recovered_1 = (by first | exact @_root_.Matrix.transpose_mul_self_eigenvalue_function | (apply _root_.Matrix.transpose_mul_self_eigenvalue_function <;> assumption) | (intros; apply _root_.Matrix.transpose_mul_self_eigenvalue_function <;> assumption)) := rfl
#print axioms recovered_1

@[simp] theorem recovered_2
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    recovered_1 A i =
      (recovered_0 A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  first
  | exact _root_.Matrix.transpose_mul_self_eigenvalue_function_apply
  | exact _root_.Matrix.transpose_mul_self_eigenvalue_function_apply (A := A) (i := i)
  | solve | apply _root_.Matrix.transpose_mul_self_eigenvalue_function_apply <;> assumption
  | solve | symm; apply _root_.Matrix.transpose_mul_self_eigenvalue_function_apply <;> assumption

#print axioms recovered_2

private theorem recovered_3
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hn : Module.finrank ℝ E = k) (hk : 0 < k)
    (hS : S.IsPositive) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  first
  | exact _root_.LinearMap.IsPositive.norm_eq_eigenvalues_zero
  | exact _root_.LinearMap.IsPositive.norm_eq_eigenvalues_zero (E := E) (S := S) (k := k) (hn := hn) (hk := hk) (hS := hS)
  | solve | apply _root_.LinearMap.IsPositive.norm_eq_eigenvalues_zero <;> assumption
  | solve | symm; apply _root_.LinearMap.IsPositive.norm_eq_eigenvalues_zero <;> assumption

#print axioms recovered_3

private theorem recovered_4
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  first
  | exact _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero
  | exact _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (E := E) (F := F) (T := T)
  | solve | apply _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero <;> assumption
  | solve | symm; apply _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero <;> assumption

#print axioms recovered_4

theorem recovered_5
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  first
  | exact _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value
  | exact _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value (A := A)
  | solve | apply _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value <;> assumption
  | solve | symm; apply _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    A.toEuclideanLin.singularValues i ^ 2 = recovered_1 A i := by
  first
  | exact _root_.Matrix.sq_singular_value_eq_transpose_mul_self_eigenvalue_function
  | exact _root_.Matrix.sq_singular_value_eq_transpose_mul_self_eigenvalue_function (A := A) (i := i)
  | solve | apply _root_.Matrix.sq_singular_value_eq_transpose_mul_self_eigenvalue_function <;> assumption
  | solve | symm; apply _root_.Matrix.sq_singular_value_eq_transpose_mul_self_eigenvalue_function <;> assumption

#print axioms recovered_6

theorem recovered_7
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    A.toEuclideanLin.singularValues 0 =
      Real.sqrt (recovered_1 A ⟨0, hn⟩) := by
  first
  | exact _root_.Matrix.max_singular_value_eq_sqrt_max_gram_eigenvalue
  | exact _root_.Matrix.max_singular_value_eq_sqrt_max_gram_eigenvalue (A := A) (hn := hn)
  | solve | apply _root_.Matrix.max_singular_value_eq_sqrt_max_gram_eigenvalue <;> assumption
  | solve | symm; apply _root_.Matrix.max_singular_value_eq_sqrt_max_gram_eigenvalue <;> assumption

#print axioms recovered_7

theorem recovered_8
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    ‖A‖ = Real.sqrt (recovered_1 A ⟨0, hn⟩) := by
  first
  | exact _root_.Matrix.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue
  | exact _root_.Matrix.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue (A := A) (hn := hn)
  | solve | apply _root_.Matrix.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue <;> assumption
  | solve | symm; apply _root_.Matrix.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_45645b9528b3f09cae7d0179
