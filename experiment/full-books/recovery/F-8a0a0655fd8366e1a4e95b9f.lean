import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_21
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8a0a0655fd8366e1a4e95b9f



-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

noncomputable section

section

variable {r m n : ℕ}

/- Definition 7.21 is `source-facing`: the textbook introduces the vector-side symmetric
functional obtained by summing the `k` largest absolute coordinates and then passes to the
`core/canonical` matrix owner given by the singular values of `X.toEuclideanLin`. The public entry
below uses that matrix-side canonical owner, while `ky_fan_vector_function` is the source-facing
vector companion. -/

/-  The Ky Fan `k`-functional on a finite real vector is the sum of the `k` largest absolute
values, counted with multiplicity. -/

noncomputable def recovered_0 (k : ℕ) (x : Fin r → ℝ) : ℝ :=
  (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum

-- Proof sketch: this is immediate from unfolding `ky_fan_vector_function`.
/-  Unfolding `ky_fan_vector_function` gives the sorted-list formula for the sum of the `k`
largest absolute values. -/

example : @recovered_0 = @_root_.ky_fan_vector_function := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (k : ℕ) (x : Fin r → ℝ) :
    ky_fan_vector_function k x =
      (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum := by
  first
  | exact _root_.ky_fan_vector_function_def
  | solve | apply _root_.ky_fan_vector_function_def <;> assumption

#print axioms recovered_1

theorem recovered_2 (k : ℕ) (v : Fin r → ℝ)
    (hv : Antitone v) (h_nonneg : ∀ i, 0 ≤ v i) :
    ky_fan_vector_function k v = ∑ i : Fin r with i.1 < k, v i := by
  first
  | exact _root_.ky_fan_vector_function_of_antitone_nonneg
  | solve | apply _root_.ky_fan_vector_function_of_antitone_nonneg <;> assumption

#print axioms recovered_2

noncomputable def recovered_3 (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i

-- Proof sketch: unfold `ky_fan_matrix_norm`; it is defined as the finite sum of the first `k`
-- singular values of `X.toEuclideanLin`.
/-  The defining formula for `ky_fan_matrix_norm` is the sum of the first `k` singular values of
the associated Euclidean linear map. -/

example : @recovered_3 = @_root_.ky_fan_matrix_norm := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm k X =
      Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.ky_fan_matrix_norm_def
  | solve | apply _root_.ky_fan_matrix_norm_def <;> assumption

#print axioms recovered_4

theorem recovered_5
    (X : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : min m n ≤ i) :
    X.toEuclideanLin.singularValues i = 0 := by
  first
  | exact _root_.singular_values_eq_zero_of_min_dim_le
  | solve | apply _root_.singular_values_eq_zero_of_min_dim_le <;> assumption

#print axioms recovered_5

theorem recovered_6
    (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i ∈ Finset.range k, X.toEuclideanLin.singularValues i =
      ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.sum_range_singular_values_eq_sum_fin_min
  | solve | apply _root_.sum_range_singular_values_eq_sum_fin_min <;> assumption

#print axioms recovered_6

theorem recovered_7
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hn : Module.finrank ℝ E = k) (hk : 0 < k)
    (hS : S.IsPositive) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  first
  | exact _root_.positive_operator_norm_eq_top_eigenvalue_real
  | solve | apply _root_.positive_operator_norm_eq_top_eigenvalue_real <;> assumption

#print axioms recovered_7

theorem recovered_8
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  first
  | exact _root_.real_operator_norm_eq_first_singular_value
  | solve | apply _root_.real_operator_norm_eq_first_singular_value <;> assumption

#print axioms recovered_8

theorem recovered_9
    (X : Matrix (Fin m) (Fin n) ℝ) :
    X.toEuclideanLin.singularValues 0 = ‖X‖ := by
  first
  | exact _root_.matrix_l2_op_norm_eq_first_singular_value
  | solve | apply _root_.matrix_l2_op_norm_eq_first_singular_value <;> assumption

#print axioms recovered_9

theorem recovered_10
    (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm k X =
      ky_fan_vector_function k (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i) := by
  first
  | exact _root_.ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values
  | solve | apply _root_.ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values <;> assumption

#print axioms recovered_10

@[simp] theorem recovered_11 (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm 1 X = X.toEuclideanLin.singularValues 0 := by
  first
  | exact _root_.ky_fan_matrix_norm_one_eq_max_singular_value
  | solve | apply _root_.ky_fan_matrix_norm_one_eq_max_singular_value <;> assumption

#print axioms recovered_11

theorem recovered_12 (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm 1 X = ‖X‖ := by
  first
  | exact _root_.ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm
  | solve | apply _root_.ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_8a0a0655fd8366e1a4e95b9f
