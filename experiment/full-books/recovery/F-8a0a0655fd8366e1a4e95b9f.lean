import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_21
import ReasLib.Analysis.InnerProductSpace.SingularValues
import ReasLib.Analysis.Matrix.KyFan
import ReasLib.Analysis.Matrix.SingularValues
import ReasLib.Analysis.Normed.KyFan
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8a0a0655fd8366e1a4e95b9f



                                                                               

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

noncomputable section

section

variable {r m n : ℕ}

                                                                                        
                                                                                          
                                                                                                  
                                                                                                
                    

                                                                                            
                                     

noncomputable def recovered_0 (k : ℕ) (x : Fin r → ℝ) : ℝ :=
  (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum

                                                                           
                                                                                           
                           

example : @recovered_0 = (by first | exact @_root_.ky_fan_vector_function | (apply _root_.ky_fan_vector_function <;> assumption) | (intros; apply _root_.ky_fan_vector_function <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (k : ℕ) (x : Fin r → ℝ) :
    ky_fan_vector_function k x =
      (((List.ofFn fun i : Fin r ↦ |x i|).mergeSort fun a b ↦ decide (a ≥ b)).take k).sum := by
  first
  | exact _root_.ky_fan_vector_function_def
  | exact _root_.ky_fan_vector_function_def (k := k) (x := x)
  | solve | apply _root_.ky_fan_vector_function_def <;> assumption
  | solve | symm; apply _root_.ky_fan_vector_function_def <;> assumption

#print axioms recovered_1

theorem recovered_2 (k : ℕ) (v : Fin r → ℝ)
    (hv : Antitone v) (h_nonneg : ∀ i, 0 ≤ v i) :
    ky_fan_vector_function k v = ∑ i : Fin r with i.1 < k, v i := by
  first
  | exact _root_.ky_fan_vector_function_of_antitone_nonneg
  | exact _root_.ky_fan_vector_function_of_antitone_nonneg (k := k) (v := v) (hv := hv) (h_nonneg := h_nonneg)
  | solve | apply _root_.ky_fan_vector_function_of_antitone_nonneg <;> assumption
  | solve | symm; apply _root_.ky_fan_vector_function_of_antitone_nonneg <;> assumption

#print axioms recovered_2

noncomputable def recovered_3 (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i

                                                                                              
                                         
                                                                                                
                                       

example : @recovered_3 = (by first | exact @_root_.ky_fan_matrix_norm | (apply _root_.ky_fan_matrix_norm <;> assumption) | (intros; apply _root_.ky_fan_matrix_norm <;> assumption)) := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm k X =
      Finset.sum (Finset.range k) fun i ↦ X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.ky_fan_matrix_norm_def
  | exact _root_.ky_fan_matrix_norm_def (k := k) (X := X)
  | solve | apply _root_.ky_fan_matrix_norm_def <;> assumption
  | solve | symm; apply _root_.ky_fan_matrix_norm_def <;> assumption

#print axioms recovered_4

theorem recovered_5
    (X : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : min m n ≤ i) :
    X.toEuclideanLin.singularValues i = 0 := by
  first
  | exact _root_.singular_values_eq_zero_of_min_dim_le
  | exact _root_.singular_values_eq_zero_of_min_dim_le (X := X) (i := i) (hi := hi)
  | solve | apply _root_.singular_values_eq_zero_of_min_dim_le <;> assumption
  | solve | symm; apply _root_.singular_values_eq_zero_of_min_dim_le <;> assumption

#print axioms recovered_5

theorem recovered_6
    (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i ∈ Finset.range k, X.toEuclideanLin.singularValues i =
      ∑ i : Fin (min m n) with i.1 < k, X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.sum_range_singular_values_eq_sum_fin_min
  | exact _root_.sum_range_singular_values_eq_sum_fin_min (k := k) (X := X)
  | solve | apply _root_.sum_range_singular_values_eq_sum_fin_min <;> assumption
  | solve | symm; apply _root_.sum_range_singular_values_eq_sum_fin_min <;> assumption

#print axioms recovered_6

theorem recovered_7
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} {k : ℕ} (hn : Module.finrank ℝ E = k) (hk : 0 < k)
    (hS : S.IsPositive) :
    ‖S.toContinuousLinearMap‖ = hS.isSymmetric.eigenvalues hn ⟨0, hk⟩ := by
  first
  | exact _root_.positive_operator_norm_eq_top_eigenvalue_real
  | exact _root_.positive_operator_norm_eq_top_eigenvalue_real (E := E) (S := S) (k := k) (hn := hn) (hk := hk) (hS := hS)
  | solve | apply _root_.positive_operator_norm_eq_top_eigenvalue_real <;> assumption
  | solve | symm; apply _root_.positive_operator_norm_eq_top_eigenvalue_real <;> assumption

#print axioms recovered_7

theorem recovered_8
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  first
  | exact _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero
  | exact _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (E := E) (F := F) (T := T)
  | solve | apply _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero <;> assumption
  | solve | symm; apply _root_.LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero <;> assumption

#print axioms recovered_8

theorem recovered_9
    (X : Matrix (Fin m) (Fin n) ℝ) :
    X.toEuclideanLin.singularValues 0 = ‖X‖ := by
  first
  | exact _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value
  | exact _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value (X := X)
  | solve | apply _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value <;> assumption
  | solve | symm; apply _root_.Matrix.l2_induced_matrix_norm_eq_max_singular_value <;> assumption

#print axioms recovered_9

theorem recovered_10
    (k : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm k X =
      ky_fan_vector_function k (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i) := by
  first
  | exact _root_.ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values
  | exact _root_.ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values (k := k) (X := X)
  | solve | apply _root_.ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values <;> assumption
  | solve | symm; apply _root_.ky_fan_matrix_norm_eq_ky_fan_vector_function_singular_values <;> assumption

#print axioms recovered_10

@[simp] theorem recovered_11 (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm 1 X = X.toEuclideanLin.singularValues 0 := by
  first
  | exact _root_.ky_fan_matrix_norm_one_eq_max_singular_value
  | exact _root_.ky_fan_matrix_norm_one_eq_max_singular_value (X := X)
  | solve | apply _root_.ky_fan_matrix_norm_one_eq_max_singular_value <;> assumption
  | solve | symm; apply _root_.ky_fan_matrix_norm_one_eq_max_singular_value <;> assumption

#print axioms recovered_11

theorem recovered_12 (X : Matrix (Fin m) (Fin n) ℝ) :
    ky_fan_matrix_norm 1 X = ‖X‖ := by
  first
  | exact _root_.ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm
  | exact _root_.ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm (X := X)
  | solve | apply _root_.ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm <;> assumption
  | solve | symm; apply _root_.ky_fan_matrix_norm_one_eq_l2_induced_matrix_norm <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_8a0a0655fd8366e1a4e95b9f
