import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_3
import ReasLib.Analysis.Matrix.OperatorNorm
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_701b6afa5d9c63e0ce24e343

open _root_.Matrix


                                                                               

namespace Matrix

open scoped Matrix

section

variable {m n : ℕ}

                                                                                           
                                         

def recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
    ∑ i : Fin m, ‖A i j‖₊ : NNReal)


example : @Matrix.recovered_0 = @_root_.Matrix.maxAbsColumnSum := rfl
#print axioms Matrix.recovered_0
abbrev maxAbsColumnSum := @Matrix.recovered_0

@[simp] theorem recovered_1 (A : Matrix (Fin m) (Fin n) ℝ) :
    maxAbsColumnSum A =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊ : NNReal) := by
  first
  | exact _root_.Matrix.maxAbsColumnSum_eq_sup
  | exact _root_.Matrix.maxAbsColumnSum_eq_sup (A := A)
  | solve | apply _root_.Matrix.maxAbsColumnSum_eq_sup <;> assumption

#print axioms Matrix.recovered_1

theorem recovered_2 (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(A.toLpLin 1 1).toContinuousLinearMap‖₊ =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊) := by
  first
  | exact _root_.Matrix.induced_l1_opNNNorm_eq_max_column_sum
  | exact _root_.Matrix.induced_l1_opNNNorm_eq_max_column_sum (A := A)
  | solve | apply _root_.Matrix.induced_l1_opNNNorm_eq_max_column_sum <;> assumption

#print axioms Matrix.recovered_2

theorem recovered_3 (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖[1,1] = maxAbsColumnSum A := by
  first
  | exact _root_.Matrix.induced_l1_norm_eq_max_column_sum
  | exact _root_.Matrix.induced_l1_norm_eq_max_column_sum (A := A)
  | solve | apply _root_.Matrix.induced_l1_norm_eq_max_column_sum <;> assumption

#print axioms Matrix.recovered_3
end

end Matrix



end Recovery_F_701b6afa5d9c63e0ce24e343
