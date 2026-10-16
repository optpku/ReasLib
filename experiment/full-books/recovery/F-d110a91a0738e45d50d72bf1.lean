import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_18
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d110a91a0738e45d50d72bf1




-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open Metric

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Proposition 4.18 is `source-facing` in the chapter norm-conjugacy API. The owner abstractions
already live upstream: Chapter 2 owns the indicator function `extendedIndicator`, and the
continuous-dual Fenchel conjugate on normed spaces is already present upstream in Chapter 4 as
`conjugate_function`. The primitive data here are therefore only the norm objective and the dual
closed unit ball; the proposition itself is the source-facing identification between those owner
objects. -/
recall extendedIndicator
recall conjugate_function
recall conjugate_function_apply

-- Proof sketch: if `‖y‖ ≤ 1`, the dual norm inequality gives `y x ≤ ‖y‖ * ‖x‖ ≤ ‖x‖`, so every
-- term `y x - ‖x‖` is at most `0`, and equality is attained at `x = 0`. If `‖y‖ > 1`, apply
-- Hahn-Banach to choose a unit vector on which `y` is arbitrarily close to its norm, then scale
-- along that direction to make `y x - ‖x‖` diverge to `∞`.
/-  Helper for Proposition 4.18: if `‖y‖ ≤ 1`, then the defining supremum for the conjugate of
`x ↦ ‖x‖` is bounded above by `0` and attained at `x = 0`. -/

lemma recovered_0
    {y : StrongDual ℝ E} (hy : ‖y‖ ≤ 1) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y = 0 := by
  first
  | exact _root_.normConjugate_eq_zero_of_norm_le_one
  | exact _root_.normConjugate_eq_zero_of_norm_le_one (y := y) (hy := hy)
  | solve | apply _root_.normConjugate_eq_zero_of_norm_le_one <;> assumption

#print axioms recovered_0

lemma recovered_1
    {y : StrongDual ℝ E} (hy : 1 < ‖y‖) :
    ∃ x : E, 0 < y x - ‖x‖ := by
  first
  | exact _root_.exists_eval_sub_norm_pos_of_one_lt_norm
  | exact _root_.exists_eval_sub_norm_pos_of_one_lt_norm (y := y) (hy := hy)
  | solve | apply _root_.exists_eval_sub_norm_pos_of_one_lt_norm <;> assumption

#print axioms recovered_1

lemma recovered_2
    (y : StrongDual ℝ E) (x : E) (n : ℕ) :
    (y ((n : ℝ) • x) : EReal) - ‖(n : ℝ) • x‖ =
      ((((n : ℝ) * (y x - ‖x‖)) : ℝ) : EReal) := by
  first
  | exact _root_.normConjugateIntegrand_natSmul
  | exact _root_.normConjugateIntegrand_natSmul (y := y) (x := x) (n := n)
  | solve | apply _root_.normConjugateIntegrand_natSmul <;> assumption

#print axioms recovered_2

lemma recovered_3
    {y : StrongDual ℝ E} (hy : 1 < ‖y‖) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y = ⊤ := by
  first
  | exact _root_.normConjugate_eq_top_of_one_lt_norm
  | exact _root_.normConjugate_eq_top_of_one_lt_norm (y := y) (hy := hy)
  | solve | apply _root_.normConjugate_eq_top_of_one_lt_norm <;> assumption

#print axioms recovered_3

theorem recovered_4
    :
    (fun y : StrongDual ℝ E ↦ conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y) =
      δ_ (closedBall (0 : StrongDual ℝ E) 1) := by
  first
  | exact _root_.norm_conjugate_eq_extendedIndicator_closedBall
  | solve | apply _root_.norm_conjugate_eq_extendedIndicator_closedBall <;> assumption

#print axioms recovered_4

theorem recovered_5
    (y : StrongDual ℝ E) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y =
      (δ_ (closedBall (0 : StrongDual ℝ E) 1)) y := by
  first
  | exact _root_.norm_conjugate_apply_eq_extendedIndicator_closedBall
  | exact _root_.norm_conjugate_apply_eq_extendedIndicator_closedBall (y := y)
  | solve | apply _root_.norm_conjugate_apply_eq_extendedIndicator_closedBall <;> assumption

#print axioms recovered_5

theorem recovered_6
    (y : StrongDual ℝ E) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y =
      if ‖y‖ ≤ 1 then (0 : EReal) else ⊤ := by
  first
  | exact _root_.norm_conjugate_eq_if_norm_le_one
  | exact _root_.norm_conjugate_eq_if_norm_le_one (y := y)
  | solve | apply _root_.norm_conjugate_eq_if_norm_le_one <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_d110a91a0738e45d50d72bf1
