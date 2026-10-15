import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_45645b9528b3f09cae7d0179

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped Matrix.Norms.L2Operator

section

variable {m n : ℕ}


theorem recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) :
    (A.transpose * A).IsHermitian := by
  first
  | exact _root_.transpose_mul_self_isHermitian
  | solve | apply _root_.transpose_mul_self_isHermitian <;> assumption

#print axioms recovered_0

noncomputable def recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (transpose_mul_self_isHermitian A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-  The `i`-th coordinate of `transpose_mul_self_eigenvalue_function A` is the `i`-th ordered
eigenvalue of the Gram matrix `Aᵀ A`. -/

example : @recovered_1 = @_root_.transpose_mul_self_eigenvalue_function := rfl
#print axioms recovered_1

@[simp] theorem recovered_2
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    transpose_mul_self_eigenvalue_function A i =
      (transpose_mul_self_isHermitian A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  first
  | exact _root_.transpose_mul_self_eigenvalue_function_apply
  | solve | apply _root_.transpose_mul_self_eigenvalue_function_apply <;> assumption

#print axioms recovered_2

private theorem recovered_3
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hn : Module.finrank ℝ E = k) (hk : 0 < k)
    (hS : S.IsPositive) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2.0.positiveOperatorNormEqTopEigenvalueReal")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2.0.positiveOperatorNormEqTopEigenvalueReal") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2.0.realOperatorNormEqFirstSingularValue")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2.0.realOperatorNormEqFirstSingularValue") <;> assumption

#print axioms recovered_4

theorem recovered_5
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  first
  | exact _root_.l2_induced_matrix_norm_eq_max_singular_value
  | solve | apply _root_.l2_induced_matrix_norm_eq_max_singular_value <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    A.toEuclideanLin.singularValues i ^ 2 = transpose_mul_self_eigenvalue_function A i := by
  first
  | exact _root_.sq_singular_value_eq_transpose_mul_self_eigenvalue_function
  | solve | apply _root_.sq_singular_value_eq_transpose_mul_self_eigenvalue_function <;> assumption

#print axioms recovered_6

theorem recovered_7
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    A.toEuclideanLin.singularValues 0 =
      Real.sqrt (transpose_mul_self_eigenvalue_function A ⟨0, hn⟩) := by
  first
  | exact _root_.max_singular_value_eq_sqrt_max_gram_eigenvalue
  | solve | apply _root_.max_singular_value_eq_sqrt_max_gram_eigenvalue <;> assumption

#print axioms recovered_7

theorem recovered_8
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    ‖A‖ = Real.sqrt (transpose_mul_self_eigenvalue_function A ⟨0, hn⟩) := by
  first
  | exact _root_.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue
  | solve | apply _root_.l2_induced_matrix_norm_eq_sqrt_max_gram_eigenvalue <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_45645b9528b3f09cae7d0179
