import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_31
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_dab23e910118e3256f0c3c08




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-
Proposition 3.31 is `source-facing` at the possible-median predicate for an indexed finite sample
and the unit-weight one-dimensional Fermat-Weber objective. The public owner for that objective is
already `fermatWeberObjective` from Definition 3.14, so the textbook sum `x ↦ ∑ i, |x - a i|` is
only a `bridge/view` description here rather than a second objective wrapper. The `core/canonical`
owner in this domain is `IsMinOn` for global minimizers. On the median side, the primitive
counting predicate remains local here, because the earlier chapter owner `median_set` is defined
on `Finset ℝ` and would erase sample multiplicities through `Finset.image`; a named set-valued
companion is still useful for downstream reuse of the indexed notion.
-/

recall IsMinOn
recall fermatWeberObjective
recall fermatWeberObjective_one_apply_eq_sum_abs

/-  A real number is a possible median of a finite real sample when at least half of the sample
lies on each side of it, counted with multiplicity. -/

def recovered_0 (a : Fin n → ℝ) (x : ℝ) : Prop :=
  2 * (Finset.univ.filter fun i ↦ a i ≤ x).card ≥ n ∧
    2 * (Finset.univ.filter fun i ↦ x ≤ a i).card ≥ n

/-  The set of possible medians of an indexed finite real sample, counted with multiplicity. -/

example : @recovered_0 = @_root_.IsPossibleMedian := rfl
#print axioms recovered_0

def recovered_1 (a : Fin n → ℝ) : Set ℝ :=
  {x | IsPossibleMedian a x}

/-  Membership in `possibleMedianSet a` is exactly the possible-median predicate. -/

example : @recovered_1 = @_root_.possibleMedianSet := rfl
#print axioms recovered_1

@[simp] theorem recovered_2 {a : Fin n → ℝ} {x : ℝ} :
    x ∈ possibleMedianSet a ↔ IsPossibleMedian a x := by
  first
  | exact _root_.mem_possibleMedianSet
  | exact _root_.mem_possibleMedianSet (a := a) (x := x)
  | solve | apply _root_.mem_possibleMedianSet <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 {a : Fin n → ℝ} {x : ℝ} :
    IsPossibleMedian a x ↔
      2 * (Finset.univ.filter fun i ↦ a i ≤ x).card ≥ n ∧
        2 * (Finset.univ.filter fun i ↦ x ≤ a i).card ≥ n := by
  first
  | exact _root_.isPossibleMedian_iff
  | exact _root_.isPossibleMedian_iff (a := a) (x := x)
  | solve | apply _root_.isPossibleMedian_iff <;> assumption

#print axioms recovered_3

lemma recovered_4 (a : Fin n → ℝ) (x : ℝ) :
    (Finset.univ.filter fun i ↦ a i ≤ x).card +
      (Finset.univ.filter fun i ↦ x < a i).card =
        n := by
  first
  | exact _root_.card_filter_le_add_card_filter_gt
  | exact _root_.card_filter_le_add_card_filter_gt (a := a) (x := x)
  | solve | apply _root_.card_filter_le_add_card_filter_gt <;> assumption

#print axioms recovered_4

lemma recovered_5 (a : Fin n → ℝ) (x : ℝ) :
    (Finset.univ.filter fun i ↦ a i < x).card +
      (Finset.univ.filter fun i ↦ x ≤ a i).card =
        n := by
  first
  | exact _root_.card_filter_lt_add_card_filter_ge
  | exact _root_.card_filter_lt_add_card_filter_ge (a := a) (x := x)
  | solve | apply _root_.card_filter_lt_add_card_filter_ge <;> assumption

#print axioms recovered_5

lemma recovered_6 {t x y : ℝ} (htx : t ≤ x) (hxy : x ≤ y) :
    |y - t| - |x - t| = y - x := by
  first
  | exact _root_.abs_sub_sub_eq_of_le_left
  | exact _root_.abs_sub_sub_eq_of_le_left (t := t) (x := x) (y := y) (htx := htx) (hxy := hxy)
  | solve | apply _root_.abs_sub_sub_eq_of_le_left <;> assumption

#print axioms recovered_6

lemma recovered_7 {t x y : ℝ} (hyx : y ≤ x) (hxt : x ≤ t) :
    |y - t| - |x - t| = x - y := by
  first
  | exact _root_.abs_sub_sub_eq_of_le_right
  | exact _root_.abs_sub_sub_eq_of_le_right (t := t) (x := x) (y := y) (hyx := hyx) (hxt := hxt)
  | solve | apply _root_.abs_sub_sub_eq_of_le_right <;> assumption

#print axioms recovered_7

lemma recovered_8
    (a : Fin n → ℝ) (x y : ℝ) (hx : IsPossibleMedian a x) (hxy : x ≤ y) :
    0 ≤ ∑ i : Fin n, (|y - a i| - |x - a i|) := by
  first
  | exact _root_.sumAbsDifferenceNonneg_of_isPossibleMedian_right
  | exact _root_.sumAbsDifferenceNonneg_of_isPossibleMedian_right (a := a) (x := x) (y := y) (hx := hx) (hxy := hxy)
  | solve | apply _root_.sumAbsDifferenceNonneg_of_isPossibleMedian_right <;> assumption

#print axioms recovered_8

lemma recovered_9
    (a : Fin n → ℝ) (x y : ℝ) (hx : IsPossibleMedian a x) (hyx : y ≤ x) :
    0 ≤ ∑ i : Fin n, (|y - a i| - |x - a i|) := by
  first
  | exact _root_.sumAbsDifferenceNonneg_of_isPossibleMedian_left
  | exact _root_.sumAbsDifferenceNonneg_of_isPossibleMedian_left (a := a) (x := x) (y := y) (hx := hx) (hyx := hyx)
  | solve | apply _root_.sumAbsDifferenceNonneg_of_isPossibleMedian_left <;> assumption

#print axioms recovered_9

lemma recovered_10
    (a : Fin n → ℝ) (x : ℝ)
    (hbad : 2 * (Finset.univ.filter fun i ↦ a i ≤ x).card < n) :
    ∃ y, fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a y <
      fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a x := by
  first
  | exact _root_.existsStrictDescentRight_of_badLeftCount
  | exact _root_.existsStrictDescentRight_of_badLeftCount (a := a) (x := x) (hbad := hbad)
  | solve | apply _root_.existsStrictDescentRight_of_badLeftCount <;> assumption

#print axioms recovered_10

lemma recovered_11
    (a : Fin n → ℝ) (x : ℝ)
    (hbad : 2 * (Finset.univ.filter fun i ↦ x ≤ a i).card < n) :
    ∃ y, fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a y <
      fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a x := by
  first
  | exact _root_.existsStrictDescentLeft_of_badRightCount
  | exact _root_.existsStrictDescentLeft_of_badRightCount (a := a) (x := x) (hbad := hbad)
  | solve | apply _root_.existsStrictDescentLeft_of_badRightCount <;> assumption

#print axioms recovered_11

lemma recovered_12
    (a : Fin n → ℝ) (x : ℝ) (hx : IsPossibleMedian a x) :
    IsMinOn (fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a) Set.univ x := by
  first
  | exact _root_.isMinOn_fermatWeberObjective_one_of_isPossibleMedian
  | exact _root_.isMinOn_fermatWeberObjective_one_of_isPossibleMedian (a := a) (x := x) (hx := hx)
  | solve | apply _root_.isMinOn_fermatWeberObjective_one_of_isPossibleMedian <;> assumption

#print axioms recovered_12

theorem recovered_13
    (a : Fin n → ℝ) (x : ℝ) :
    IsPossibleMedian a x ↔
      IsMinOn (fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a) Set.univ x := by
  first
  | exact _root_.isPossibleMedian_iff_isMinOn_fermatWeberObjective_one
  | exact _root_.isPossibleMedian_iff_isMinOn_fermatWeberObjective_one (a := a) (x := x)
  | solve | apply _root_.isPossibleMedian_iff_isMinOn_fermatWeberObjective_one <;> assumption

#print axioms recovered_13

theorem recovered_14 (a : Fin n → ℝ) :
    possibleMedianSet a =
      unconstrained_problem_solutions (fermatWeberObjective (fun _ : Fin n ↦ (1 : ℝ)) a) := by
  first
  | exact _root_.possibleMedianSet_eq_globalMinimizers_fermatWeberObjective_one
  | exact _root_.possibleMedianSet_eq_globalMinimizers_fermatWeberObjective_one (a := a)
  | solve | apply _root_.possibleMedianSet_eq_globalMinimizers_fermatWeberObjective_one <;> assumption

#print axioms recovered_14
end



end Recovery_F_dab23e910118e3256f0c3c08
