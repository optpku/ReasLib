import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7cff8795eca1d1074fc53f67

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

noncomputable section

open scoped BigOperators

section

variable {n : ℕ}

local notation "E" => WithLp (⊤ : ENNReal) (Fin n → ℝ)

                                                                              
                                         

private theorem recovered_0 [NeZero n] (x : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (x j) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.expSum_pos")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.expSum_pos") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.expSum_pos") <;> assumption

#print axioms recovered_0

private theorem recovered_1 (a : WithLp 1 (Fin n → ℝ)) :
    ‖LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (WithLp.ofLp a))‖ = ‖a‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.lpPairingDual_top_operatorNorm_eq_l1")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.lpPairingDual_top_operatorNorm_eq_l1") (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.lpPairingDual_top_operatorNorm_eq_l1") <;> assumption

#print axioms recovered_1

private theorem recovered_2 [NeZero n] (x : E) (i : Fin n) :
    softmax_point x.ofLp i ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmax_point_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmax_point_le_one") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmax_point_le_one") <;> assumption

#print axioms recovered_2

private theorem recovered_3 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 1 - a * b := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.abs_sub_le_one_sub_mul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.abs_sub_le_one_sub_mul") (a := a) (b := b) (ha := ha) (hb := hb)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.abs_sub_le_one_sub_mul") <;> assumption

#print axioms recovered_3

private theorem recovered_4 [NeZero n] (x : E) :
    HasFDerivAt
      (fun z : E ↦ (log_sum_exp_function z.ofLp).toReal)
      (LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (softmax_point x.ofLp)))
      x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.logSumExpLinfty_hasFDerivAt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.logSumExpLinfty_hasFDerivAt") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.logSumExpLinfty_hasFDerivAt") <;> assumption

#print axioms recovered_4

private theorem recovered_5 [NeZero n]
    (x s : E) (hs : ‖s‖ ≤ 1) :
    ∑ i, softmax_point x.ofLp i *
        |WithLp.ofLp s i - dotProduct (WithLp.ofLp s) (softmax_point x.ofLp)| ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmaxWeightedDeviation_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmaxWeightedDeviation_le_one") (x := x) (s := s) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmaxWeightedDeviation_le_one") <;> assumption

#print axioms recovered_5

private theorem recovered_6 [NeZero n]
    (x y s : E) (hs : ‖s‖ ≤ 1) :
    |dotProduct (WithLp.ofLp s) (fun i ↦ softmax_point y.ofLp i - softmax_point x.ofLp i)| ≤
      ‖y - x‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmaxDifference_pairing_bound")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmaxDifference_pairing_bound") (x := x) (y := y) (s := s) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_9.0.softmaxDifference_pairing_bound") <;> assumption

#print axioms recovered_6

theorem recovered_7 (n : ℕ) :
    is_l_smooth_on
      (fun x : WithLp (⊤ : ENNReal) (Fin n → ℝ) ↦ (log_sum_exp_function x.ofLp).toReal)
      Set.univ
      1 := by
  first
  | exact _root_.log_sum_exp_linfty_function_is_one_smooth
  | exact _root_.log_sum_exp_linfty_function_is_one_smooth (n := n)
  | solve | apply _root_.log_sum_exp_linfty_function_is_one_smooth <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_7cff8795eca1d1074fc53f67
