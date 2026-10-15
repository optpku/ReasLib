import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section03
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_88e7a230f86e60330ed55b27



open scoped BigOperators

section Chap01
section Section03

/-  Proposition 1.3.1:
(i) `|x| ≥ 0`, and `|x| = 0` if and only if `x = 0`.
(ii) `| -x| = |x|` for all real `x`.
(iii) `|x * y| = |x| * |y|` for all real `x, y`.
(iv) `|x| ^ 2 = x ^ 2` for all real `x`.
(v) `|x| ≤ y` if and only if `-y ≤ x ∧ x ≤ y`.
(vi) `-(|x|) ≤ x ∧ x ≤ |x|` for all real `x`. -/

theorem recovered_0 (x y : ℝ) :
    (0 ≤ |x| ∧ (|x| = 0 ↔ x = 0)) ∧
      (|-x| = |x|) ∧
      (|x * y| = |x| * |y|) ∧
      (|x| ^ 2 = x ^ 2) ∧
      (|x| ≤ y ↔ (-y ≤ x ∧ x ≤ y)) ∧
      (-|x| ≤ x ∧ x ≤ |x|) := by
  first
  | exact _root_.abs_basic_properties
  | solve | apply _root_.abs_basic_properties <;> assumption

#print axioms recovered_0

theorem recovered_1 (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  first
  | exact _root_.real_abs_add_le
  | solve | apply _root_.real_abs_add_le <;> assumption

#print axioms recovered_1

theorem recovered_2 (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  first
  | exact _root_.abs_abs_sub_abs_le_abs_sub
  | solve | apply _root_.abs_abs_sub_abs_le_abs_sub <;> assumption

#print axioms recovered_2

theorem recovered_3 (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  first
  | exact _root_.real_abs_sub_le
  | solve | apply _root_.real_abs_sub_le <;> assumption

#print axioms recovered_3

theorem recovered_4 {n : ℕ} (f : Fin n → ℝ) :
    |∑ i, f i| ≤ ∑ i, |f i| := by
  first
  | exact _root_.real_abs_sum_le_sum_abs
  | solve | apply _root_.real_abs_sum_le_sum_abs <;> assumption

#print axioms recovered_4

lemma recovered_5 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 5) :
    |x| ≤ 5 := by
  first
  | exact _root_.abs_x_le_five_of_mem_interval
  | solve | apply _root_.abs_x_le_five_of_mem_interval <;> assumption

#print axioms recovered_5

lemma recovered_6 (x : ℝ) :
    |x ^ 2 - 9 * x + 1| ≤ |x| ^ 2 + 9 * |x| + 1 := by
  first
  | exact _root_.abs_quad_le_linear_in_abs
  | solve | apply _root_.abs_quad_le_linear_in_abs <;> assumption

#print axioms recovered_6

lemma recovered_7 {a : ℝ} (ha0 : 0 ≤ |a|) (ha : |a| ≤ 5) :
    |a| ^ 2 + 9 * |a| + 1 ≤ (71 : ℝ) := by
  first
  | exact _root_.poly_bound_at_abs_le_five
  | solve | apply _root_.poly_bound_at_abs_le_five <;> assumption

#print axioms recovered_7

lemma recovered_8 (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 5) :
    |x ^ 2 - 9 * x + 1| ≤ (71 : ℝ) := by
  first
  | exact _root_.abs_quadratic_bound_on_interval
  | solve | apply _root_.abs_quadratic_bound_on_interval <;> assumption

#print axioms recovered_8

def recovered_9 (D : Set ℝ) (f : D → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : D, |f x| ≤ M

/-  Proposition 1.3.7: If `f, g : D → ℝ` are bounded functions on a nonempty
set `D` with `f x ≤ g x` for every `x ∈ D`, then the supremum of the range of
`f` is at most the supremum of the range of `g`, and the infimum of the range
of `f` is at most the infimum of the range of `g`. -/

example : @recovered_9 = @_root_.isBoundedOnReal := rfl
#print axioms recovered_9

lemma recovered_10 {D : Set ℝ} (hD : D.Nonempty) {f g : D → ℝ}
    (hf : isBoundedOnReal D f) (hg : isBoundedOnReal D g) (hfg : ∀ x : D, f x ≤ g x) :
    sSup (Set.range f) ≤ sSup (Set.range g) ∧ sInf (Set.range f) ≤ sInf (Set.range g) := by
  first
  | exact _root_.sup_inf_monotone_on_nonempty
  | solve | apply _root_.sup_inf_monotone_on_nonempty <;> assumption

#print axioms recovered_10
end Section03
end Chap01



end Recovery_F_88e7a230f86e60330ed55b27
