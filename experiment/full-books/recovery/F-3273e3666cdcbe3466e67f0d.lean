import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3273e3666cdcbe3466e67f0d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

noncomputable section

open Matrix
open scoped BigOperators

                                                                                           
                                                                                        
                                                                                               
                                                                                                
                                                                                               
                     

section

variable {n : ℕ}

local notation "E" => Fin n → ℝ

                                                                                
                                                                                              

def recovered_0 : E → EReal :=
  fun x ↦ ((Real.log (∑ j : Fin n, Real.exp (x j)) : ℝ) : EReal)

                                                                                                
                                    
                                                                                                

example : @recovered_0 = @_root_.log_sum_exp_function := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : E) :
    log_sum_exp_function x = ((Real.log (∑ j : Fin n, Real.exp (x j)) : ℝ) : EReal) := by
  first
  | exact _root_.log_sum_exp_function_apply
  | exact _root_.log_sum_exp_function_apply (x := x)
  | solve | apply _root_.log_sum_exp_function_apply <;> assumption

#print axioms recovered_1
variable [NeZero n]

                                                                                              
                                                                             

private theorem recovered_2 :
    IsProperExtendedRealFunction (negative_entropy_on_stdSimplex n) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.negativeEntropyOnStdSimplex_isProper")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.negativeEntropyOnStdSimplex_isProper") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    {y x : E} (hy : y ∈ stdSimplex ℝ (Fin n)) :
    (((dotProductEquiv ℝ (Fin n) y x : ℝ) : EReal) - log_sum_exp_function x) ≤
      ((∑ i, y i * Real.log (y i) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpObjective_le_negativeEntropy_of_memStdSimplex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpObjective_le_negativeEntropy_of_memStdSimplex") (y := y) (x := x) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpObjective_le_negativeEntropy_of_memStdSimplex") <;> assumption

#print axioms recovered_3

private theorem recovered_4 (c : ℝ) :
    log_sum_exp_function (fun _ : Fin n ↦ c) = ((c + Real.log (n : ℝ) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpOnConstVector")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpOnConstVector") (c := c)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpOnConstVector") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (y : E) (c : ℝ) :
    (((dotProductEquiv ℝ (Fin n) y) (fun _ : Fin n ↦ c) : ℝ) : EReal) -
        log_sum_exp_function (fun _ : Fin n ↦ c) =
      (((c * (∑ i, y i - 1) - Real.log (n : ℝ) : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.constantVectorObjective_value")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.constantVectorObjective_value") (y := y) (c := c)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.constantVectorObjective_value") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    {y : E} (hy : y ∈ stdSimplex ℝ (Fin n)) {r : ℝ}
    (hr : r < ∑ i, y i * Real.log (y i)) :
    ∃ x : E, (r : EReal) < (((dotProductEquiv ℝ (Fin n) y x : ℝ) : EReal) - log_sum_exp_function x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.existsLogSumExpWitness_gt_of_ltEntropy_onStdSimplex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.existsLogSumExpWitness_gt_of_ltEntropy_onStdSimplex") (y := y) (hy := hy) (r := r) (hr := hr)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.existsLogSumExpWitness_gt_of_ltEntropy_onStdSimplex") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    {y : E} (hy : y ∉ stdSimplex ℝ (Fin n)) :
    conjugate_function log_sum_exp_function (dotProductEquiv ℝ (Fin n) y) = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpConjugate_eq_top_of_notMemStdSimplex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpConjugate_eq_top_of_notMemStdSimplex") (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_17.0.logSumExpConjugate_eq_top_of_notMemStdSimplex") <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    (fun y : E ↦ conjugate_function log_sum_exp_function (dotProductEquiv ℝ (Fin n) y)) =
      negative_entropy_on_stdSimplex n := by
  first
  | exact _root_.log_sum_exp_function_conjugate
  | solve | apply _root_.log_sum_exp_function_conjugate <;> assumption

#print axioms recovered_8

theorem recovered_9 (y : E) :
    conjugate_function log_sum_exp_function (dotProductEquiv ℝ (Fin n) y) =
      negative_entropy_on_stdSimplex n y := by
  first
  | exact _root_.log_sum_exp_function_conjugate_eq
  | exact _root_.log_sum_exp_function_conjugate_eq (y := y)
  | solve | apply _root_.log_sum_exp_function_conjugate_eq <;> assumption

#print axioms recovered_9

@[simp] theorem recovered_10
    {y : E} (hy : y ∈ stdSimplex ℝ (Fin n)) :
    conjugate_function log_sum_exp_function (dotProductEquiv ℝ (Fin n) y) =
      ((∑ i, y i * Real.log (y i) : ℝ) : EReal) := by
  first
  | exact _root_.log_sum_exp_function_conjugate_of_mem
  | exact _root_.log_sum_exp_function_conjugate_of_mem (y := y) (hy := hy)
  | solve | apply _root_.log_sum_exp_function_conjugate_of_mem <;> assumption

#print axioms recovered_10

@[simp] theorem recovered_11
    {y : E} (hy : y ∉ stdSimplex ℝ (Fin n)) :
    conjugate_function log_sum_exp_function (dotProductEquiv ℝ (Fin n) y) = ⊤ := by
  first
  | exact _root_.log_sum_exp_function_conjugate_of_not_mem
  | exact _root_.log_sum_exp_function_conjugate_of_not_mem (y := y) (hy := hy)
  | solve | apply _root_.log_sum_exp_function_conjugate_of_not_mem <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_3273e3666cdcbe3466e67f0d
