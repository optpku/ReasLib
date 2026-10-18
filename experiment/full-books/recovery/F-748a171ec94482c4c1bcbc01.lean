import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_748a171ec94482c4c1bcbc01

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

attribute [local instance] Classical.propDecidable

section

/-  Helper for Example 6.21: the scalar penalty `nonnegative_linear_penalty μ` is lower
semicontinuous. -/

private theorem recovered_0 (mu : ℝ) :
    LowerSemicontinuous (nonnegative_linear_penalty mu) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.lowerSemicontinuousNonnegativeLinearPenalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.lowerSemicontinuousNonnegativeLinearPenalty") (mu := mu)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.lowerSemicontinuousNonnegativeLinearPenalty") <;> assumption

#print axioms recovered_0

private theorem recovered_1 (mu : ℝ) :
    is_convex_function (nonnegative_linear_penalty mu) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.isConvexNonnegativeLinearPenalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.isConvexNonnegativeLinearPenalty") (mu := mu)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.isConvexNonnegativeLinearPenalty") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (lam t : ℝ) (hlam : 0 < lam) (ht : 0 ≤ t) :
    prox[nonnegative_linear_penalty (-lam)] t = {t + lam} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.proxNonnegativeLinearPenaltyNegEqSingletonAddOfNonneg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.proxNonnegativeLinearPenaltyNegEqSingletonAddOfNonneg") (lam := lam) (t := t) (hlam := hlam) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_21.0.proxNonnegativeLinearPenaltyNegEqSingletonAddOfNonneg") <;> assumption

#print axioms recovered_2

theorem recovered_3 (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[norm_penalty (-lam)] x =
      if x = 0 then Metric.sphere 0 lam else {(1 + lam / ‖x‖) • x} := by
  first
  | exact _root_.prox_norm_penalty_neg_eq_piecewise
  | exact _root_.prox_norm_penalty_neg_eq_piecewise (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_norm_penalty_neg_eq_piecewise <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (lam : ℝ) (hlam : 0 < lam) :
    prox[norm_penalty (-lam)] (0 : E) = Metric.sphere 0 lam := by
  first
  | exact _root_.prox_norm_penalty_neg_at_zero
  | exact _root_.prox_norm_penalty_neg_at_zero (lam := lam) (hlam := hlam)
  | solve | apply _root_.prox_norm_penalty_neg_at_zero <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (lam : ℝ) (hlam : 0 < lam) {u : E} :
    u ∈ prox[norm_penalty (-lam)] (0 : E) ↔ ‖u‖ = lam := by
  first
  | exact _root_.mem_prox_norm_penalty_neg_at_zero_iff
  | exact _root_.mem_prox_norm_penalty_neg_at_zero_iff (lam := lam) (hlam := hlam) (u := u)
  | solve | apply _root_.mem_prox_norm_penalty_neg_at_zero_iff <;> assumption

#print axioms recovered_5

theorem recovered_6
    (lam : ℝ) (hlam : 0 < lam) {x : E} (hx : x ≠ 0) :
    prox[norm_penalty (-lam)] x = {(1 + lam / ‖x‖) • x} := by
  first
  | exact _root_.prox_norm_penalty_neg_of_ne_zero
  | exact _root_.prox_norm_penalty_neg_of_ne_zero (lam := lam) (hlam := hlam) (x := x) (hx := hx)
  | solve | apply _root_.prox_norm_penalty_neg_of_ne_zero <;> assumption

#print axioms recovered_6

@[simp] theorem recovered_7
    (lam : ℝ) (hlam : 0 < lam) {x u : E} (hx : x ≠ 0) :
    u ∈ prox[norm_penalty (-lam)] x ↔ u = (1 + lam / ‖x‖) • x := by
  first
  | exact _root_.mem_prox_norm_penalty_neg_of_ne_zero_iff
  | exact _root_.mem_prox_norm_penalty_neg_of_ne_zero_iff (lam := lam) (hlam := hlam) (x := x) (u := u) (hx := hx)
  | solve | apply _root_.mem_prox_norm_penalty_neg_of_ne_zero_iff <;> assumption

#print axioms recovered_7
end

end



end Recovery_F_748a171ec94482c4c1bcbc01
