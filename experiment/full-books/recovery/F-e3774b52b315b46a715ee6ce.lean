import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_20
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_2
import ReasLib.Analysis.Matrix.Schatten
import ReasLib.Analysis.Matrix.SingularValues
import ReasLib.Analysis.Normed.Lp.PiLp
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e3774b52b315b46a715ee6ce




                                                                               

open Matrix WithLp
open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

                                                                                              
                                                                                               
                                                                                    
                                                                                          
                                                                                

                                                                                            
                                

noncomputable def recovered_0 (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖


example : @recovered_0 = (by first | exact @_root_.matrix_schatten_norm | (apply _root_.matrix_schatten_norm <;> assumption) | (intros; apply _root_.matrix_schatten_norm <;> assumption)) := rfl
#print axioms recovered_0

                                                                                               
                                                                                                
                   
                                                                                                
                

@[simp] theorem recovered_1 (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    matrix_schatten_norm p X =
      ‖toLp p (fun i : Fin (min m n) ↦ X.toEuclideanLin.singularValues i)‖ := by
  first
  | exact _root_.matrix_schatten_norm_def
  | exact _root_.matrix_schatten_norm_def (p := p) (X := X)
  | solve | apply _root_.matrix_schatten_norm_def <;> assumption
  | solve | symm; apply _root_.matrix_schatten_norm_def <;> assumption

#print axioms recovered_1

theorem recovered_2 (p : ENNReal) [Fact (1 ≤ p)]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrix_schatten_norm p X := by
  first
  | exact _root_.matrix_schatten_norm_nonneg
  | exact _root_.matrix_schatten_norm_nonneg (p := p) (X := X)
  | solve | apply _root_.matrix_schatten_norm_nonneg <;> assumption
  | solve | symm; apply _root_.matrix_schatten_norm_nonneg <;> assumption

#print axioms recovered_2

theorem recovered_3
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(1 : ENNReal)] X =
      ∑ i : Fin (min m n), X.toEuclideanLin.singularValues i := by
  first
  | exact _root_.matrix_schatten_one_norm_eq_sum_singular_values
  | exact _root_.matrix_schatten_one_norm_eq_sum_singular_values (X := X)
  | solve | apply _root_.matrix_schatten_one_norm_eq_sum_singular_values <;> assumption
  | solve | symm; apply _root_.matrix_schatten_one_norm_eq_sum_singular_values <;> assumption

#print axioms recovered_3

lemma recovered_4 {k : ℕ} (hk : 0 < k) {f : Fin k → ℝ}
    (hf_mono : Antitone f) (hf_nonneg : ∀ i, 0 ≤ f i) :
    ‖toLp (⊤ : ENNReal) f‖ = f ⟨0, hk⟩ := by
  first
  | exact _root_.linfty_norm_eq_first_of_antitone_nonneg
  | exact _root_.linfty_norm_eq_first_of_antitone_nonneg (k := k) (hk := hk) (f := f) (hf_mono := hf_mono) (hf_nonneg := hf_nonneg)
  | solve | apply _root_.linfty_norm_eq_first_of_antitone_nonneg <;> assumption
  | solve | symm; apply _root_.linfty_norm_eq_first_of_antitone_nonneg <;> assumption

#print axioms recovered_4

theorem recovered_5
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = X.toEuclideanLin.singularValues 0 := by
  first
  | exact _root_.matrix_schatten_top_norm_eq_first_singular_value
  | exact _root_.matrix_schatten_top_norm_eq_first_singular_value (X := X)
  | solve | apply _root_.matrix_schatten_top_norm_eq_first_singular_value <;> assumption
  | solve | symm; apply _root_.matrix_schatten_top_norm_eq_first_singular_value <;> assumption

#print axioms recovered_5
section L2Operator

open scoped Matrix.Norms.L2Operator

                                                                                                

theorem recovered_6
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[⊤] X = ‖X‖ := by
  first
  | exact _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm
  | exact _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm (X := X)
  | solve | apply _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm <;> assumption
  | solve | symm; apply _root_.matrix_schatten_top_norm_eq_l2_induced_matrix_norm <;> assumption

#print axioms recovered_6
end L2Operator

                                                                                                
                                                          
                                                                                                 

theorem recovered_7
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) := by
  first
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values (X := X)
  | solve | apply _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values <;> assumption
  | solve | symm; apply _root_.matrix_schatten_two_norm_eq_sqrt_sum_sq_singular_values <;> assumption

#print axioms recovered_7

lemma recovered_8
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X) := by
  first
  | exact _root_.sum_sq_singular_values_eq_trace_transpose_mul
  | exact _root_.sum_sq_singular_values_eq_trace_transpose_mul (X := X)
  | solve | apply _root_.sum_sq_singular_values_eq_trace_transpose_mul <;> assumption
  | solve | symm; apply _root_.sum_sq_singular_values_eq_trace_transpose_mul <;> assumption

#print axioms recovered_8

theorem recovered_9
    (X : Matrix (Fin m) (Fin n) ℝ) :
    S_[(2 : ENNReal)] X =
      Real.sqrt (Matrix.trace (Xᵀ * X)) := by
  first
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul
  | exact _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul (X := X)
  | solve | apply _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul <;> assumption
  | solve | symm; apply _root_.matrix_schatten_two_norm_eq_sqrt_trace_transpose_mul <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_e3774b52b315b46a715ee6ce
