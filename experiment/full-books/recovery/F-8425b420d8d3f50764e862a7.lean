import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8425b420d8d3f50764e862a7



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/-  Helper for Theorem 4.5: the real inner product on scalars is ordinary multiplication. -/

lemma recovered_0 (a b : ℝ) : inner ℝ a b = a * b := by
  first
  | exact _root_.Real.inner_apply
  | exact _root_.Real.inner_apply (a := a) (b := b)
  | solve | apply _root_.Real.inner_apply <;> assumption

#print axioms recovered_0

lemma recovered_1
    (y : ℝ) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y =
      sSup (Set.range fun x : ℝ ↦ (((x * y - Real.exp x : ℝ)) : EReal)) := by
  first
  | exact _root_.expConjugateObjective_eq_sSup
  | exact _root_.expConjugateObjective_eq_sSup (y := y)
  | solve | apply _root_.expConjugateObjective_eq_sSup <;> assumption

#print axioms recovered_1

lemma recovered_2
    {x y : ℝ} (hy : 0 < y) :
    (((x * y - Real.exp x : ℝ)) : EReal) ≤ ((y * Real.log y - y : ℝ) : EReal) := by
  first
  | exact _root_.expObjective_le_of_pos
  | exact _root_.expObjective_le_of_pos (x := x) (y := y) (hy := hy)
  | solve | apply _root_.expObjective_le_of_pos <;> assumption

#print axioms recovered_2

lemma recovered_3
    {y : ℝ} (hy : 0 < y) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ((y * Real.log y - y : ℝ) : EReal) := by
  first
  | exact _root_.expConjugateObjective_eq_of_pos
  | exact _root_.expConjugateObjective_eq_of_pos (y := y) (hy := hy)
  | solve | apply _root_.expConjugateObjective_eq_of_pos <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) 0 = (0 : EReal) := by
  first
  | exact _root_.expConjugateObjective_eq_zero
  | solve | apply _root_.expConjugateObjective_eq_zero <;> assumption

#print axioms recovered_4

lemma recovered_5
    {y : ℝ} (hy : y < 0) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ⊤ := by
  first
  | exact _root_.expConjugateObjective_eq_top_of_neg
  | exact _root_.expConjugateObjective_eq_top_of_neg (y := y) (hy := hy)
  | solve | apply _root_.expConjugateObjective_eq_top_of_neg <;> assumption

#print axioms recovered_5

theorem recovered_6
    (y : ℝ) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y =
      if 0 ≤ y then ((y * Real.log y - y : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.exp_conjugate_function_eq
  | exact _root_.exp_conjugate_function_eq (y := y)
  | solve | apply _root_.exp_conjugate_function_eq <;> assumption

#print axioms recovered_6

theorem recovered_7
    {y : ℝ} (hy : 0 ≤ y) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ((y * Real.log y - y : ℝ) : EReal) := by
  first
  | exact _root_.exp_conjugate_function_eq_of_nonneg
  | exact _root_.exp_conjugate_function_eq_of_nonneg (y := y) (hy := hy)
  | solve | apply _root_.exp_conjugate_function_eq_of_nonneg <;> assumption

#print axioms recovered_7

theorem recovered_8
    {y : ℝ} (hy : y < 0) :
    ((fun x : ℝ ↦ (Real.exp x : EReal))∗) y = ⊤ := by
  first
  | exact _root_.exp_conjugate_function_eq_of_neg
  | exact _root_.exp_conjugate_function_eq_of_neg (y := y) (hy := hy)
  | solve | apply _root_.exp_conjugate_function_eq_of_neg <;> assumption

#print axioms recovered_8


end


end Recovery_F_8425b420d8d3f50764e862a7
