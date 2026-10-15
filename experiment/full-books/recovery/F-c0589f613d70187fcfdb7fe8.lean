import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section02
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c0589f613d70187fcfdb7fe8




section Chap02
section Section02

/-  Lemma 2.2.1 (Squeeze lemma): If real sequences `a`, `x`, `b` satisfy
`a n ≤ x n ≤ b n` for every `n`, and both `a` and `b` converge to the same
limit `l`, then `x` also converges to `l`, so
`lim_{n → ∞} x_n = lim_{n → ∞} a_n = lim_{n → ∞} b_n`. -/

lemma recovered_0 {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergesTo x l := by
  first
  | exact _root_.squeeze_converges
  | solve | apply _root_.squeeze_converges <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergentSequence x := by
  first
  | exact _root_.squeeze_convergentSequence
  | solve | apply _root_.squeeze_convergentSequence <;> assumption

#print axioms recovered_1

lemma recovered_2 :
    ∀ n : ℕ,
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ∧
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1) := by
  first
  | exact _root_.inv_mul_sqrt_bounds
  | solve | apply _root_.inv_mul_sqrt_bounds <;> assumption

#print axioms recovered_2

lemma recovered_3 :
    ConvergesTo
      (fun n : ℕ =>
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) 0 := by
  first
  | exact _root_.inv_mul_sqrt_converges_to_zero
  | solve | apply _root_.inv_mul_sqrt_converges_to_zero <;> assumption

#print axioms recovered_3

lemma recovered_4 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m)
    (hxy : ∀ n : ℕ, x n ≤ y n) :
    l ≤ m := by
  first
  | exact _root_.limit_le_of_pointwise_le
  | solve | apply _root_.limit_le_of_pointwise_le <;> assumption

#print axioms recovered_4

lemma recovered_5 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) : 0 ≤ l := by
  first
  | exact _root_.limit_nonneg_of_pointwise_nonneg
  | solve | apply _root_.limit_nonneg_of_pointwise_nonneg <;> assumption

#print axioms recovered_5

lemma recovered_6 {x : RealSequence} {a l : ℝ}
    (hx : ConvergesTo x l) (hax : ∀ n : ℕ, a ≤ x n) : a ≤ l := by
  first
  | exact _root_.limit_lower_bound_of_pointwise
  | solve | apply _root_.limit_lower_bound_of_pointwise <;> assumption

#print axioms recovered_6

lemma recovered_7 {x : RealSequence} {b l : ℝ}
    (hx : ConvergesTo x l) (hxb : ∀ n : ℕ, x n ≤ b) : l ≤ b := by
  first
  | exact _root_.limit_upper_bound_of_pointwise
  | solve | apply _root_.limit_upper_bound_of_pointwise <;> assumption

#print axioms recovered_7

lemma recovered_8 :
    (∀ {x : RealSequence} {l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, 0 ≤ x n) → 0 ≤ l) ∧
      (∀ {x : RealSequence} {a b l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, a ≤ x n) → (∀ n : ℕ, x n ≤ b) →
          a ≤ l ∧ l ≤ b) := by
  first
  | exact _root_.limit_nonneg_and_between_bounds
  | solve | apply _root_.limit_nonneg_and_between_bounds <;> assumption

#print axioms recovered_8

lemma recovered_9 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n + y n) (l + m) := by
  first
  | exact _root_.limit_add_of_convergent
  | solve | apply _root_.limit_add_of_convergent <;> assumption

#print axioms recovered_9

lemma recovered_10 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n - y n) (l - m) := by
  first
  | exact _root_.limit_sub_of_convergent
  | solve | apply _root_.limit_sub_of_convergent <;> assumption

#print axioms recovered_10

lemma recovered_11 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n * y n) (l * m) := by
  first
  | exact _root_.limit_mul_of_convergent
  | solve | apply _root_.limit_mul_of_convergent <;> assumption

#print axioms recovered_11

lemma recovered_12 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) (hm : m ≠ 0)
    (hy_ne_zero : ∀ n : ℕ, y n ≠ 0) :
    ConvergesTo (fun n : ℕ => x n / y n) (l / m) := by
  first
  | exact _root_.limit_div_of_convergent
  | solve | apply _root_.limit_div_of_convergent <;> assumption

#print axioms recovered_12

lemma recovered_13 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) :
    ConvergesTo (fun n : ℕ => Real.sqrt (x n)) (Real.sqrt l) := by
  first
  | exact _root_.limit_sqrt_of_nonneg
  | solve | apply _root_.limit_sqrt_of_nonneg <;> assumption

#print axioms recovered_13

lemma recovered_14 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) :
    ConvergesTo (fun n : ℕ => |x n|) |l| := by
  first
  | exact _root_.limit_abs_of_convergent
  | solve | apply _root_.limit_abs_of_convergent <;> assumption

#print axioms recovered_14

lemma recovered_15 {x : RealSequence}
    (hx : ConvergentSequence x) :
    ConvergentSequence (fun n : ℕ => |x n|) := by
  first
  | exact _root_.abs_convergentSequence
  | solve | apply _root_.abs_convergentSequence <;> assumption

#print axioms recovered_15

noncomputable def recovered_16 : RealSequence :=
  fun n =>
    Nat.recOn n (2 : ℝ)
      (fun _ x_n => x_n - (x_n ^ 2 - 2) / (2 * x_n))

/-  Every term of the Newton sequence for `√2` is positive, so the recurrence
is well-defined. -/

example : @recovered_16 = @_root_.sqrtTwoNewtonSequence := rfl
#print axioms recovered_16

lemma recovered_17 : ∀ n : ℕ, 0 < sqrtTwoNewtonSequence n := by
  first
  | exact _root_.sqrtTwoNewtonSequence_pos
  | solve | apply _root_.sqrtTwoNewtonSequence_pos <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    ∀ n : ℕ, 0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2 := by
  first
  | exact _root_.sqrtTwoNewtonSequence_sq_sub_two_nonneg
  | solve | apply _root_.sqrtTwoNewtonSequence_sq_sub_two_nonneg <;> assumption

#print axioms recovered_18

lemma recovered_19 :
    MonotoneDecreasingSequence sqrtTwoNewtonSequence := by
  first
  | exact _root_.sqrtTwoNewtonSequence_monotone
  | solve | apply _root_.sqrtTwoNewtonSequence_monotone <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  first
  | exact _root_.sqrtTwoNewtonSequence_tendsto
  | solve | apply _root_.sqrtTwoNewtonSequence_tendsto <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    (∀ n : ℕ, 0 < sqrtTwoNewtonSequence n) ∧
      MonotoneDecreasingSequence sqrtTwoNewtonSequence ∧
        ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  first
  | exact _root_.sqrtTwoNewtonSequence_converges
  | solve | apply _root_.sqrtTwoNewtonSequence_converges <;> assumption

#print axioms recovered_21

def recovered_22 (x₁ : ℝ) : RealSequence :=
  fun n => Nat.recOn n x₁ (fun _ x_n => x_n ^ 2 + x_n)

/-  Lower bound for the quadratic recursion started at `1`. -/

example : @recovered_22 = @_root_.quadraticRecursiveSequence := rfl
#print axioms recovered_22

lemma recovered_23 :
    ∀ n : ℕ, quadraticRecursiveSequence 1 n ≥ (n : ℝ) + 1 := by
  first
  | exact _root_.quadraticRecursiveSequence_one_lower_bound
  | solve | apply _root_.quadraticRecursiveSequence_one_lower_bound <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    ¬ BoundedSequence (quadraticRecursiveSequence 1) := by
  first
  | exact _root_.quadraticRecursiveSequence_unbounded
  | solve | apply _root_.quadraticRecursiveSequence_unbounded <;> assumption

#print axioms recovered_24

lemma recovered_25 :
    ¬ ConvergentSequence (quadraticRecursiveSequence 1) := by
  first
  | exact _root_.quadraticRecursiveSequence_diverges
  | solve | apply _root_.quadraticRecursiveSequence_diverges <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    ∀ n : ℕ, quadraticRecursiveSequence 0 n = 0 := by
  first
  | exact _root_.quadraticRecursiveSequence_zero_eq_zero
  | solve | apply _root_.quadraticRecursiveSequence_zero_eq_zero <;> assumption

#print axioms recovered_26

lemma recovered_27 :
    ConvergesTo (quadraticRecursiveSequence 0) 0 := by
  first
  | exact _root_.quadraticRecursiveSequence_zero_converges
  | solve | apply _root_.quadraticRecursiveSequence_zero_converges <;> assumption

#print axioms recovered_27

lemma recovered_28 {x a : RealSequence} {x₀ : ℝ}
    (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergesTo x x₀ := by
  first
  | exact _root_.converges_of_abs_sub_le_converging_to_zero
  | solve | apply _root_.converges_of_abs_sub_le_converging_to_zero <;> assumption

#print axioms recovered_28

lemma recovered_29 {x a : RealSequence}
    {x₀ : ℝ} (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergentSequence x := by
  first
  | exact _root_.convergentSequence_of_abs_sub_le_converging_to_zero
  | solve | apply _root_.convergentSequence_of_abs_sub_le_converging_to_zero <;> assumption

#print axioms recovered_29

lemma recovered_30 {c : ℝ} (hc_pos : 0 < c) :
    (c < 1 → ConvergesTo (fun n : ℕ => c ^ n) 0) ∧
      (1 < c → ¬ BoundedSequence (fun n : ℕ => c ^ n)) := by
  first
  | exact _root_.pow_sequence_converges_or_unbounded
  | solve | apply _root_.pow_sequence_converges_or_unbounded <;> assumption

#print axioms recovered_30

lemma recovered_31 {x : RealSequence} {L : ℝ}
    (hx_ne : ∀ n : ℕ, x n ≠ 0)
    (hL : ConvergesTo (fun n : ℕ => |x (n + 1)| / |x n|) L) :
    (L < 1 → ConvergesTo x 0) ∧ (1 < L → ¬ BoundedSequence x) := by
  first
  | exact _root_.ratio_test_for_sequences
  | solve | apply _root_.ratio_test_for_sequences <;> assumption

#print axioms recovered_31

lemma recovered_32 :
    ∀ n : ℕ, (2 : ℝ) ^ n / (Nat.factorial n) ≠ 0 := by
  first
  | exact _root_.pow_two_over_factorial_nonzero
  | solve | apply _root_.pow_two_over_factorial_nonzero <;> assumption

#print axioms recovered_32

lemma recovered_33 :
    ConvergesTo
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) 0 := by
  first
  | exact _root_.pow_two_over_factorial_ratio_limit
  | solve | apply _root_.pow_two_over_factorial_ratio_limit <;> assumption

#print axioms recovered_33

lemma recovered_34 :
    ConvergesTo (fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n)) 0 := by
  first
  | exact _root_.pow_two_over_factorial_converges_to_zero
  | solve | apply _root_.pow_two_over_factorial_converges_to_zero <;> assumption

#print axioms recovered_34

lemma recovered_35 :
    ConvergesTo (fun n : ℕ => ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ))) 1 := by
  first
  | exact _root_.nth_root_sequence_converges_to_one
  | solve | apply _root_.nth_root_sequence_converges_to_one <;> assumption

#print axioms recovered_35
end Section02
end Chap02



end Recovery_F_c0589f613d70187fcfdb7fe8
