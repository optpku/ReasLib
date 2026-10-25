import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_29
import ReasLib.Analysis.Matrix.Frobenius
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dbcbab22aa996f5f76b3c42e

open _root_.Matrix


                                                                               

open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable (m n : ℕ)

                                                                                          
                                                                           
                                                                                          
                        
#check (Matrix (Fin m) (Fin n) ℝ)

variable {m n : ℕ}

namespace Matrix

                                                                            
                              

private def recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) :
    WithLp 2 (Fin m → WithLp 2 (Fin n → ℝ)) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j

                                                                                       

example : @Matrix.recovered_0 = (by first | exact @_root_.Matrix.frobeniusToLp | (apply _root_.Matrix.frobeniusToLp <;> assumption) | (intros; apply _root_.Matrix.frobeniusToLp <;> assumption)) := rfl
#print axioms Matrix.recovered_0
abbrev frobeniusToLp := @Matrix.recovered_0

@[instance_reducible] def recovered_1 :
    InnerProductSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := by
  letI : InnerProductSpace ℝ (WithLp 2 (Fin m → WithLp 2 (Fin n → ℝ))) := inferInstance
  refine
    { inner := fun A B ↦ inner ℝ (frobeniusToLp A) (frobeniusToLp B)
      norm_sq_eq_re_inner := ?_
      conj_inner_symm := ?_
      add_left := ?_
      smul_left := ?_ }
  · intro A
    change ‖frobeniusToLp A‖ ^ 2 = RCLike.re (inner ℝ (frobeniusToLp A) (frobeniusToLp A))
    exact norm_sq_eq_re_inner (frobeniusToLp A)
  · intro A B
    change star (inner ℝ (frobeniusToLp B) (frobeniusToLp A)) =
        inner ℝ (frobeniusToLp A) (frobeniusToLp B)
    exact inner_conj_symm (frobeniusToLp A) (frobeniusToLp B)
  · intro A B C
    simpa [frobeniusToLp] using
      inner_add_left (frobeniusToLp A) (frobeniusToLp B) (frobeniusToLp C)
  · intro A B r
    simpa [frobeniusToLp] using
      inner_smul_left (frobeniusToLp A) (frobeniusToLp B) r


example : @Matrix.recovered_1 = (by first | exact @_root_.Matrix.frobeniusInnerProductSpace | (apply _root_.Matrix.frobeniusInnerProductSpace <;> assumption) | (intros; apply _root_.Matrix.frobeniusInnerProductSpace <;> assumption)) := rfl
#print axioms Matrix.recovered_1
namespace Norms.Frobenius

attribute [scoped instance] Matrix.frobeniusInnerProductSpace

end Norms.Frobenius

end Matrix

                                                                                                
                                                                                 
                                                                                                
                             

theorem recovered_2 (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Aᵀ * B) = ∑ i, ∑ j, A i j * B i j := by
  first
  | exact _root_.trace_transpose_mul_eq_sum_entrywise_mul
  | exact _root_.trace_transpose_mul_eq_sum_entrywise_mul (A := A) (B := B)
  | solve | apply _root_.trace_transpose_mul_eq_sum_entrywise_mul <;> assumption
  | solve | symm; apply _root_.trace_transpose_mul_eq_sum_entrywise_mul <;> assumption

#print axioms recovered_2
namespace Matrix

                                                                                    

theorem recovered_3 (A B : Matrix (Fin m) (Fin n) ℝ) :
    inner ℝ A B = Matrix.trace (Bᵀ * A) := by
  first
  | exact _root_.Matrix.inner_eq_trace_transpose_mul
  | exact _root_.Matrix.inner_eq_trace_transpose_mul (A := A) (B := B)
  | solve | apply _root_.Matrix.inner_eq_trace_transpose_mul <;> assumption
  | solve | symm; apply _root_.Matrix.inner_eq_trace_transpose_mul <;> assumption

#print axioms Matrix.recovered_3
end Matrix

end


end


end Recovery_F_dbcbab22aa996f5f76b3c42e
