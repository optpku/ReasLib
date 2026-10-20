import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_33
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_29
import ReasLib.Analysis.Matrix.Frobenius
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2f920a5da2b1e470ce5b64bc



                                                                               

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

#check (Matrix.frobeniusNormedAddCommGroup :
  NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ))

                                                                                          

theorem recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = √(Matrix.trace (Aᵀ * A)) := by
  first
  | exact _root_.frobenius_norm_eq_sqrt_trace_transpose_mul
  | exact _root_.frobenius_norm_eq_sqrt_trace_transpose_mul (A := A)
  | solve | apply _root_.frobenius_norm_eq_sqrt_trace_transpose_mul <;> assumption
  | solve | symm; apply _root_.frobenius_norm_eq_sqrt_trace_transpose_mul <;> assumption

#print axioms recovered_0

theorem recovered_1 (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  first
  | exact _root_.trace_transpose_mul_eq_sum_sq_entries
  | exact _root_.trace_transpose_mul_eq_sum_sq_entries (A := A)
  | solve | apply _root_.trace_transpose_mul_eq_sum_sq_entries <;> assumption
  | solve | symm; apply _root_.trace_transpose_mul_eq_sum_sq_entries <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_2f920a5da2b1e470ce5b64bc
