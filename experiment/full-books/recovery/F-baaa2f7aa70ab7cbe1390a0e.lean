import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_27
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_baaa2f7aa70ab7cbe1390a0e









-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

/- Lemma 8.27 is `source-facing`: it records two explicit bounds for ratios of finite sums of the
harmonic sequence and the inverse-square-root sequence that appear in the dynamic stepsize
analysis. The canonical owners here are `Finset.range` and `Finset.Icc` for the finite sums, with
`Real.log` and `Real.sqrt` for the analytic bounds. The four recurring finite sums are exposed
directly as named source-facing quantities so nearby Chapter 8 rate bounds can reuse them without
repeating the raw `Finset.sum` expressions. -/

/-  The prefix harmonic sum `∑_{n=0}^k 1 / (n + 1)` appearing in Lemma 8.27 (1). -/

def recovered_0 (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun n ↦ 1 / (n + 1 : ℝ)

/-  The prefix inverse-square-root sum `∑_{n=0}^k 1 / √(n + 1)` appearing in Lemma 8.27 (1). -/

example : @recovered_0 = @_root_.harmonicPrefixSum := rfl
#print axioms recovered_0

def recovered_1 (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun n ↦ 1 / Real.sqrt (n + 1 : ℝ)

/-  The half-tail harmonic sum `∑_{n=⌊k/2⌋}^k 1 / (n + 1)` appearing in Lemma 8.27 (2). -/

example : @recovered_1 = @_root_.inverseSqrtPrefixSum := rfl
#print axioms recovered_1

def recovered_2 (k : ℕ) : ℝ :=
  Finset.sum (Finset.Icc (k / 2) k) fun n ↦ 1 / (n + 1 : ℝ)

/-  The half-tail inverse-square-root sum `∑_{n=⌊k/2⌋}^k 1 / √(n + 1)` appearing in
Lemma 8.27 (2). -/

example : @recovered_2 = @_root_.harmonicHalfTailSum := rfl
#print axioms recovered_2

def recovered_3 (k : ℕ) : ℝ :=
  Finset.sum (Finset.Icc (k / 2) k) fun n ↦ 1 / Real.sqrt (n + 1 : ℝ)


example : @recovered_3 = @_root_.inverseSqrtHalfTailSum := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (k : ℕ) :
    harmonicPrefixSum k =
      Finset.sum (Finset.range (k + 1)) (fun n ↦ 1 / (n + 1 : ℝ)) := by
  first
  | exact _root_.harmonicPrefixSum_eq_sum
  | solve | apply _root_.harmonicPrefixSum_eq_sum <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (k : ℕ) :
    inverseSqrtPrefixSum k =
      Finset.sum (Finset.range (k + 1)) (fun n ↦ 1 / Real.sqrt (n + 1 : ℝ)) := by
  first
  | exact _root_.inverseSqrtPrefixSum_eq_sum
  | solve | apply _root_.inverseSqrtPrefixSum_eq_sum <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 (k : ℕ) :
    harmonicHalfTailSum k =
      Finset.sum (Finset.Icc (k / 2) k) (fun n ↦ 1 / (n + 1 : ℝ)) := by
  first
  | exact _root_.harmonicHalfTailSum_eq_sum
  | solve | apply _root_.harmonicHalfTailSum_eq_sum <;> assumption

#print axioms recovered_6

@[simp] theorem recovered_7 (k : ℕ) :
    inverseSqrtHalfTailSum k =
      Finset.sum (Finset.Icc (k / 2) k) (fun n ↦ 1 / Real.sqrt (n + 1 : ℝ)) := by
  first
  | exact _root_.inverseSqrtHalfTailSum_eq_sum
  | solve | apply _root_.inverseSqrtHalfTailSum_eq_sum <;> assumption

#print axioms recovered_7

lemma recovered_8 : (2 : ℝ) / 3 ≤ Real.log 3 := by
  first
  | exact _root_.two_thirds_le_log_three
  | solve | apply _root_.two_thirds_le_log_three <;> assumption

#print axioms recovered_8

lemma recovered_9 (k : ℕ) :
    harmonicPrefixSum k ≤ 1 + Real.log ((k : ℝ) + 1) := by
  first
  | exact _root_.harmonicPrefixSum_le_one_add_log
  | solve | apply _root_.harmonicPrefixSum_le_one_add_log <;> assumption

#print axioms recovered_9

lemma recovered_10 (k : ℕ) :
    Real.sqrt ((k : ℝ) + 1) ≤ inverseSqrtPrefixSum k := by
  first
  | exact _root_.sqrt_le_inverseSqrtPrefixSum
  | solve | apply _root_.sqrt_le_inverseSqrtPrefixSum <;> assumption

#print axioms recovered_10

lemma recovered_11 (k : ℕ) (hk : 4 ≤ k) :
    harmonicHalfTailSum k ≤ Real.log 3 := by
  first
  | exact _root_.harmonicHalfTailSum_le_logThree_of_four_le
  | solve | apply _root_.harmonicHalfTailSum_le_logThree_of_four_le <;> assumption

#print axioms recovered_11

lemma recovered_12 (k : ℕ) :
    Real.sqrt ((k : ℝ) + 2) / 4 ≤ inverseSqrtHalfTailSum k := by
  first
  | exact _root_.sqrt_div_four_le_inverseSqrtHalfTailSum
  | solve | apply _root_.sqrt_div_four_le_inverseSqrtHalfTailSum <;> assumption

#print axioms recovered_12

lemma recovered_13 : harmonicHalfTailSum 1 = (3 : ℝ) / 2 := by
  first
  | exact _root_.harmonicHalfTailSum_one
  | solve | apply _root_.harmonicHalfTailSum_one <;> assumption

#print axioms recovered_13

lemma recovered_14 : harmonicHalfTailSum 2 = (5 : ℝ) / 6 := by
  first
  | exact _root_.harmonicHalfTailSum_two
  | solve | apply _root_.harmonicHalfTailSum_two <;> assumption

#print axioms recovered_14

lemma recovered_15 : harmonicHalfTailSum 3 = (13 : ℝ) / 12 := by
  first
  | exact _root_.harmonicHalfTailSum_three
  | solve | apply _root_.harmonicHalfTailSum_three <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    inverseSqrtHalfTailSum 1 = 1 + 1 / Real.sqrt 2 := by
  first
  | exact _root_.inverseSqrtHalfTailSum_one
  | solve | apply _root_.inverseSqrtHalfTailSum_one <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    inverseSqrtHalfTailSum 2 = 1 / Real.sqrt 2 + 1 / Real.sqrt 3 := by
  first
  | exact _root_.inverseSqrtHalfTailSum_two
  | solve | apply _root_.inverseSqrtHalfTailSum_two <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    inverseSqrtHalfTailSum 3 = 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2 := by
  first
  | exact _root_.inverseSqrtHalfTailSum_three
  | solve | apply _root_.inverseSqrtHalfTailSum_three <;> assumption

#print axioms recovered_18

lemma recovered_19 :
    (3 : ℝ) / 2 ≤ inverseSqrtHalfTailSum 1 := by
  first
  | exact _root_.one_add_invSqrtTwo_le_inverseSqrtHalfTailSum_one
  | solve | apply _root_.one_add_invSqrtTwo_le_inverseSqrtHalfTailSum_one <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    (1 : ℝ) ≤ inverseSqrtHalfTailSum 2 := by
  first
  | exact _root_.one_le_inverseSqrtHalfTailSum_two
  | solve | apply _root_.one_le_inverseSqrtHalfTailSum_two <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    (3 : ℝ) / 2 ≤ inverseSqrtHalfTailSum 3 := by
  first
  | exact _root_.threeHalves_le_inverseSqrtHalfTailSum_three
  | solve | apply _root_.threeHalves_le_inverseSqrtHalfTailSum_three <;> assumption

#print axioms recovered_21

lemma recovered_22
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    (D + harmonicPrefixSum k) / inverseSqrtPrefixSum k ≤
      (D + 1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1) := by
  first
  | exact _root_.harmonic_prefix_ratio_le_log_bound
  | solve | apply _root_.harmonic_prefix_ratio_le_log_bound <;> assumption

#print axioms recovered_22

lemma recovered_23
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) :
    (D + harmonicHalfTailSum k) / inverseSqrtHalfTailSum k ≤
      (4 * (D + Real.log 3)) / Real.sqrt ((k : ℝ) + 2) := by
  first
  | exact _root_.harmonic_half_tail_ratio_le_log_three_bound
  | solve | apply _root_.harmonic_half_tail_ratio_le_log_three_bound <;> assumption

#print axioms recovered_23
end


end


end Recovery_F_baaa2f7aa70ab7cbe1390a0e
