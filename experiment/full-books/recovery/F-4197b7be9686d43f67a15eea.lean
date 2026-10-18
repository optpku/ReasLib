import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4197b7be9686d43f67a15eea

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

open scoped BigOperators Gradient

noncomputable section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

                                                                                            
                                                                                 
                                                                                     
                                                                                          
                                                                 

recall log_sum_exp_function

                                                                                     

private abbrev recovered_0 (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (softmax_point x.ofLp)

                                                                             

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxVec") := rfl
#print axioms recovered_0
abbrev softmaxVec := @recovered_0

private theorem recovered_1 [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    softmax_point x.ofLp i ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmax_point_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmax_point_le_one") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmax_point_le_one") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    {a b : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_le_one : a ≤ 1) (hb_le_one : b ≤ 1) :
    (a - b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.sq_le_sub_mul_log_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.sq_le_sub_mul_log_sub") (a := a) (b := b) (ha_pos := ha_pos) (hb_pos := hb_pos) (ha_le_one := ha_le_one) (hb_le_one := hb_le_one)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.sq_le_sub_mul_log_sub") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ i, u.ofLp i * v.ofLp i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.realInner_eq_sum_mul_ofLp")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.realInner_eq_sum_mul_ofLp") (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.realInner_eq_sum_mul_ofLp") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (x v : EuclideanSpace ℝ (Fin n)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (softmaxVec x)) v =
      ∑ i, softmax_point x.ofLp i * v.ofLp i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxVec_toDual_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxVec_toDual_apply") (x := x) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxVec_toDual_apply") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (hn : 0 < n) (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ i,
      (softmax_point x.ofLp i - softmax_point y.ofLp i) *
        (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i)) =
      inner ℝ (softmaxVec x - softmaxVec y) (x - y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxLogPairing_eq_realInner")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxLogPairing_eq_realInner") (hn := hn) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.softmaxLogPairing_eq_realInner") <;> assumption

#print axioms recovered_5

private theorem recovered_6 (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (log_sum_exp_function y.ofLp).toReal)
      (softmaxVec x) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.hasGradientAt_logSumExpToReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.hasGradientAt_logSumExpToReal") (hn := hn) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.hasGradientAt_logSumExpToReal") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (hn : 0 < n) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖softmaxVec x - softmaxVec y‖ ≤ ‖x - y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.norm_softmax_point_sub_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.norm_softmax_point_sub_le") (hn := hn) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_8.0.norm_softmax_point_sub_le") <;> assumption

#print axioms recovered_7

theorem recovered_8 (n : ℕ) :
    is_l_smooth_on
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (log_sum_exp_function x).toReal)
      Set.univ 1 := by
  first
  | exact _root_.log_sum_exp_l2_function_is_one_smooth
  | exact _root_.log_sum_exp_l2_function_is_one_smooth (n := n)
  | solve | apply _root_.log_sum_exp_l2_function_is_one_smooth <;> assumption

#print axioms recovered_8


end


end Recovery_F_4197b7be9686d43f67a15eea
