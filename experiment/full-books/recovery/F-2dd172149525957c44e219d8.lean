import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2dd172149525957c44e219d8




-- Declarations for this item will be appended below by the statement pipeline.

open InnerProductSpace (toDualMap)

noncomputable section

/- Proposition 4.9 is `source-facing`: it computes the conjugate of the hinge loss on `ℝ`.
The `core/canonical` owner abstractions already live upstream as the indicator `δ_ C` from
Chapter 2 and the primal-space conjugate `f∗` from Definition 4.1. This file therefore keeps
only the hinge-loss integrand as primitive data, states the conjugacy formula in the chapter's
canonical primal-space notation, and provides the dual-space `toDualMap ℝ ℝ` specialization as a
thin bridge companion. -/

recall conjugate_function_primal_apply

/-  The hinge-loss example `x ↦ max (1 - x, 0)`, viewed as an `EReal`-valued function. -/

def recovered_0 : ℝ → EReal :=
  fun x ↦ (max (1 - x) 0 : EReal)

/-  Evaluating `hinge_loss` at `x` returns `max (1 - x, 0)` as an extended real number. -/

example : @recovered_0 = @_root_.hinge_loss := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : ℝ) :
    hinge_loss x = (max (1 - x) 0 : EReal) := by
  first
  | exact _root_.hinge_loss_apply
  | exact _root_.hinge_loss_apply (x := x)
  | solve | apply _root_.hinge_loss_apply <;> assumption

#print axioms recovered_1

lemma recovered_2 {x y : ℝ} (hx : x ≤ 1) :
    ((toDualMap ℝ ℝ y x : EReal) - hinge_loss x) = ((((1 + y) * x - 1 : ℝ)) : EReal) := by
  first
  | exact _root_.hingeLossFenchelIntegrand_eq_of_le_one
  | exact _root_.hingeLossFenchelIntegrand_eq_of_le_one (x := x) (y := y) (hx := hx)
  | solve | apply _root_.hingeLossFenchelIntegrand_eq_of_le_one <;> assumption

#print axioms recovered_2

lemma recovered_3 {x y : ℝ} (hx : 1 ≤ x) :
    ((toDualMap ℝ ℝ y x : EReal) - hinge_loss x) = (((x * y : ℝ)) : EReal) := by
  first
  | exact _root_.hingeLossFenchelIntegrand_eq_of_one_le
  | exact _root_.hingeLossFenchelIntegrand_eq_of_one_le (x := x) (y := y) (hx := hx)
  | solve | apply _root_.hingeLossFenchelIntegrand_eq_of_one_le <;> assumption

#print axioms recovered_3

lemma recovered_4 {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    (hinge_loss∗) y = (y : EReal) := by
  first
  | exact _root_.hingeLossConjugate_eq_of_mem_Icc
  | exact _root_.hingeLossConjugate_eq_of_mem_Icc (y := y) (hy := hy)
  | solve | apply _root_.hingeLossConjugate_eq_of_mem_Icc <;> assumption

#print axioms recovered_4

lemma recovered_5 {y : ℝ} (hy : 0 < y) :
    (hinge_loss∗) y = ⊤ := by
  first
  | exact _root_.hingeLossConjugate_eq_top_of_pos
  | exact _root_.hingeLossConjugate_eq_top_of_pos (y := y) (hy := hy)
  | solve | apply _root_.hingeLossConjugate_eq_top_of_pos <;> assumption

#print axioms recovered_5

lemma recovered_6 {y : ℝ} (hy : y < -1) :
    (hinge_loss∗) y = ⊤ := by
  first
  | exact _root_.hingeLossConjugate_eq_top_of_lt_negOne
  | exact _root_.hingeLossConjugate_eq_top_of_lt_negOne (y := y) (hy := hy)
  | solve | apply _root_.hingeLossConjugate_eq_top_of_lt_negOne <;> assumption

#print axioms recovered_6

theorem recovered_7 (y : ℝ) :
    (hinge_loss∗) y = (y : EReal) + (δ_ (Set.Icc (-1 : ℝ) 0)) y := by
  first
  | exact _root_.hinge_loss_conjugate_eq
  | exact _root_.hinge_loss_conjugate_eq (y := y)
  | solve | apply _root_.hinge_loss_conjugate_eq <;> assumption

#print axioms recovered_7

theorem recovered_8 (y : ℝ) :
    conjugate_function hinge_loss (toDualMap ℝ ℝ y) =
      (y : EReal) + (δ_ (Set.Icc (-1 : ℝ) 0)) y := by
  first
  | exact _root_.hinge_loss_conjugate_eq_dual
  | exact _root_.hinge_loss_conjugate_eq_dual (y := y)
  | solve | apply _root_.hinge_loss_conjugate_eq_dual <;> assumption

#print axioms recovered_8


end


end Recovery_F_2dd172149525957c44e219d8
