import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section03
import ReasLib.Algebra.BigOperators.SummationByParts
import ReasLib.Analysis.Analytic.AbelLimit
import ReasLib.Analysis.Series.ConditionalConvergence
import ReasLib.Analysis.Series.SummationByParts
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_04be0eb276a4cf3317b40b7e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




open scoped BigOperators

section Chap04
section Section03

                                                                              

lemma recovered_0 (a b : ℕ → ℝ) (n : ℕ) :
    (a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n)
      = a (n + 1) * b (n + 1) - a n * b n := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.BigOperators.SummationByParts.0.Finset.forwardDiff_mul_step")
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.BigOperators.SummationByParts.0.Finset.forwardDiff_mul_step") (a := a) (b := b) (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Algebra.BigOperators.SummationByParts.0.Finset.forwardDiff_mul_step") <;> assumption

#print axioms recovered_0

lemma recovered_1 (a b : ℕ → ℝ) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        ((a (n + 1) - a n) * b n + a (n + 1) * (b (n + 1) - b n)))
        = a N * b N - a 0 * b 0
  := by
  first
  | exact _root_.Finset.sum_range_forwardDiff_mul_add_mul_forwardDiff
  | exact _root_.Finset.sum_range_forwardDiff_mul_add_mul_forwardDiff (a := a) (b := b)
  | solve | apply _root_.Finset.sum_range_forwardDiff_mul_add_mul_forwardDiff <;> assumption

#print axioms recovered_1

lemma recovered_2 (a b : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n)
      = a N * b N - a 0 * b 0 - ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n) := by
  first
  | exact _root_.Finset.sum_range_forwardDiff_mul
  | exact _root_.Finset.sum_range_forwardDiff_mul (a := a) (b := b) (N := N)
  | solve | apply _root_.Finset.sum_range_forwardDiff_mul <;> assumption

#print axioms recovered_2

lemma recovered_3
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n)) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
      Filter.atTop
      (nhds (A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) := by
  first
  | exact _root_.Real.tendsto_sum_range_mul_forwardDiff
  | exact _root_.Real.tendsto_sum_range_mul_forwardDiff (a := a) (b := b) (A := A) (B := B) (ha := ha) (hb := hb) (hconv := hconv)
  | solve | apply _root_.Real.tendsto_sum_range_mul_forwardDiff <;> assumption

#print axioms recovered_3

lemma recovered_4
    (a b : ℕ → ℝ) (A B S : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hhasSumForward : HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) S) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - S := by
  first
  | exact _root_.Real.tsum_forwardDiff_mul_eq_of_hasSum
  | exact _root_.Real.tsum_forwardDiff_mul_eq_of_hasSum (a := a) (b := b) (A := A) (B := B) (S := S) (ha := ha) (hb := hb) (hconv := hconv) (hhasSumForward := hhasSumForward)
  | solve | apply _root_.Real.tsum_forwardDiff_mul_eq_of_hasSum <;> assumption

#print axioms recovered_4

lemma recovered_5
    (a b : ℕ → ℝ) (A B S : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hhasSumForward : HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) S) :
    Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
      (∑' n : ℕ, (a (n + 1) - a n) * b n) =
        A * B - a 0 * b 0 - S := by
  first
  | exact _root_.helperForLemma_4_3_1_formula_with_hasSumForwardDifference
  | exact _root_.helperForLemma_4_3_1_formula_with_hasSumForwardDifference (a := a) (b := b) (A := A) (B := B) (S := S) (ha := ha) (hb := hb) (hconv := hconv) (hhasSumForward := hhasSumForward)
  | solve | apply _root_.helperForLemma_4_3_1_formula_with_hasSumForwardDifference <;> assumption

#print axioms recovered_5

lemma recovered_6
    (a b : ℕ → ℝ) (A B S : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hhasSumForward : HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) S) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n) := by
  first
  | exact _root_.helperForLemma_4_3_1_tsumIdentity_of_hasSumForwardDifference
  | exact _root_.helperForLemma_4_3_1_tsumIdentity_of_hasSumForwardDifference (a := a) (b := b) (A := A) (B := B) (S := S) (ha := ha) (hb := hb) (hconv := hconv) (hhasSumForward := hhasSumForward)
  | solve | apply _root_.helperForLemma_4_3_1_tsumIdentity_of_hasSumForwardDifference <;> assumption

#print axioms recovered_6

lemma recovered_7
    (a b : ℕ → ℝ) (A B S : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hhasSumForward : HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) S) :
    Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
      (∑' n : ℕ, (a (n + 1) - a n) * b n) =
        A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n) := by
  first
  | exact _root_.helperForLemma_4_3_1_formula_with_explicitForwardHasSum
  | exact _root_.helperForLemma_4_3_1_formula_with_explicitForwardHasSum (a := a) (b := b) (A := A) (B := B) (S := S) (ha := ha) (hb := hb) (hconv := hconv) (hhasSumForward := hhasSumForward)
  | solve | apply _root_.helperForLemma_4_3_1_formula_with_explicitForwardHasSum <;> assumption

#print axioms recovered_7

lemma recovered_8
    (a b : ℕ → ℝ)
    (hsummableForward : Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) :
    HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))
      (∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) := by
  first
  | exact _root_.Summable.hasSum
  | exact _root_.Summable.hasSum (a := a) (b := b) (hsummableForward := hsummableForward)
  | solve | apply _root_.Summable.hasSum <;> assumption

#print axioms recovered_8

lemma recovered_9
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hsummableForward : Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n) := by
  first
  | exact _root_.Real.tsum_forwardDiff_mul_eq
  | exact _root_.Real.tsum_forwardDiff_mul_eq (a := a) (b := b) (A := A) (B := B) (ha := ha) (hb := hb) (hconv := hconv) (hsummableForward := hsummableForward)
  | solve | apply _root_.Real.tsum_forwardDiff_mul_eq <;> assumption

#print axioms recovered_9

lemma recovered_10
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hsummableForward : Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) :
    Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
      (∑' n : ℕ, (a (n + 1) - a n) * b n) =
        A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n) := by
  first
  | exact _root_.helperForLemma_4_3_1_formula_with_forwardSummable
  | exact _root_.helperForLemma_4_3_1_formula_with_forwardSummable (a := a) (b := b) (A := A) (B := B) (ha := ha) (hb := hb) (hconv := hconv) (hsummableForward := hsummableForward)
  | solve | apply _root_.helperForLemma_4_3_1_formula_with_forwardSummable <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1)) Filter.atTop (nhds 0) := by
  first
  | exact _root_.Real.tendsto_alternatingHarmonic
  | solve | apply _root_.Real.tendsto_alternatingHarmonic <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ¬ Summable (fun n : ℕ => ((-1 : ℝ) ^ (n + 1) / (n + 2) - (-1 : ℝ) ^ n / (n + 1))) := by
  first
  | exact _root_.Real.not_summable_forwardDiff_alternatingHarmonic
  | solve | apply _root_.Real.not_summable_forwardDiff_alternatingHarmonic <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬ Summable (fun n : ℕ => b (n + 1) - b n) := by
  first
  | exact _root_.helperForLemma_4_3_1_notSummable_forwardDifference_of_explicitB
  | solve | apply _root_.helperForLemma_4_3_1_notSummable_forwardDifference_of_explicitB <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
  first
  | exact _root_.helperForLemma_4_3_1_notSummable_weightedForwardDiff_of_explicitData
  | solve | apply _root_.helperForLemma_4_3_1_notSummable_weightedForwardDiff_of_explicitData <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    Filter.Tendsto a Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
  first
  | exact _root_.helperForLemma_4_3_1_explicitDataWithConcreteLimits
  | solve | apply _root_.helperForLemma_4_3_1_explicitDataWithConcreteLimits <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
      Filter.atTop
      (nhds (-1 : ℝ)) := by
  first
  | exact _root_.helperForLemma_4_3_1_explicitWeightedForwardDiff_partialSums_tendsto
  | solve | apply _root_.helperForLemma_4_3_1_explicitWeightedForwardDiff_partialSums_tendsto <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    ∃ (f : ℕ → ℝ) (L : ℝ),
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds L) ∧
      ¬ Summable f := by
  first
  | exact _root_.Real.exists_tendsto_sum_range_not_summable
  | solve | apply _root_.Real.exists_tendsto_sum_range_not_summable <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    ∃ (a b : ℕ → ℝ) (A B : ℝ),
      Filter.Tendsto a Filter.atTop (nhds A) ∧
      Filter.Tendsto b Filter.atTop (nhds B) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬ Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) := by
  first
  | exact _root_.Real.exists_summationByParts_not_summable
  | solve | apply _root_.Real.exists_summationByParts_not_summable <;> assumption

#print axioms recovered_18

lemma recovered_19 :
    ¬
      (∀ (a b : ℕ → ℝ) (A B : ℝ),
        Filter.Tendsto a Filter.atTop (nhds A) →
        Filter.Tendsto b Filter.atTop (nhds B) →
        Summable (fun n : ℕ => (a (n + 1) - a n) * b n) →
        Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) := by
  first
  | exact _root_.helperForLemma_4_3_1_universalForwardSummableFalse
  | solve | apply _root_.helperForLemma_4_3_1_universalForwardSummableFalse <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬
      (Filter.Tendsto a Filter.atTop (nhds (1 : ℝ)) →
        Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) →
        Summable (fun n : ℕ => (a (n + 1) - a n) * b n) →
        Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) := by
  first
  | exact _root_.helperForLemma_4_3_1_explicitForwardImplicationFalseAtConcreteLimits
  | solve | apply _root_.helperForLemma_4_3_1_explicitForwardImplicationFalseAtConcreteLimits <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    ¬
      (∀ (a b : ℕ → ℝ) (A B : ℝ),
        Filter.Tendsto a Filter.atTop (nhds A) →
        Filter.Tendsto b Filter.atTop (nhds B) →
        Summable (fun n : ℕ => (a (n + 1) - a n) * b n) →
        (Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
          (∑' n : ℕ, (a (n + 1) - a n) * b n) =
            A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n))) := by
  first
  | exact _root_.helperForLemma_4_3_1_universalConclusionFalse
  | solve | apply _root_.helperForLemma_4_3_1_universalConclusionFalse <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    ∃ (a b : ℕ → ℝ) (A B : ℝ),
      Filter.Tendsto a Filter.atTop (nhds A) ∧
      Filter.Tendsto b Filter.atTop (nhds B) ∧
      Summable (fun n : ℕ => (a (n + 1) - a n) * b n) ∧
      ¬
        (Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
          (∑' n : ℕ, (a (n + 1) - a n) * b n) =
            A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) := by
  first
  | exact _root_.helperForLemma_4_3_1_existsCounterexampleToConclusion
  | solve | apply _root_.helperForLemma_4_3_1_existsCounterexampleToConclusion <;> assumption

#print axioms recovered_22

lemma recovered_23 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬
      (Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
        (∑' n : ℕ, (a (n + 1) - a n) * b n) =
          (1 : ℝ) * 0 - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) := by
  first
  | exact _root_.helperForLemma_4_3_1_explicitDataRefutesConclusionAtConcreteLimits
  | solve | apply _root_.helperForLemma_4_3_1_explicitDataRefutesConclusionAtConcreteLimits <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬
      (Summable (fun n : ℕ => (a (n + 1) - a n) * b n) →
        Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) := by
  first
  | exact _root_.helperForLemma_4_3_1_explicitForwardSummableImplicationFalse
  | solve | apply _root_.helperForLemma_4_3_1_explicitForwardSummableImplicationFalse <;> assumption

#print axioms recovered_24

lemma recovered_25
    (hUniversal :
      ∀ (a b : ℕ → ℝ) (A B : ℝ),
        Filter.Tendsto a Filter.atTop (nhds A) →
        Filter.Tendsto b Filter.atTop (nhds B) →
        Summable (fun n : ℕ => (a (n + 1) - a n) * b n) →
        (Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
          (∑' n : ℕ, (a (n + 1) - a n) * b n) =
            A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n))) :
    False := by
  first
  | exact _root_.helperForLemma_4_3_1_universalProofLeadsToFalse
  | exact _root_.helperForLemma_4_3_1_universalProofLeadsToFalse (hUniversal := hUniversal)
  | solve | apply _root_.helperForLemma_4_3_1_universalProofLeadsToFalse <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    let a : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / (n + 1)
    ¬
      (Filter.Tendsto a Filter.atTop (nhds (1 : ℝ)) →
        Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) →
        Summable (fun n : ℕ => (a (n + 1) - a n) * b n) →
        (Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) ∧
          (∑' n : ℕ, (a (n + 1) - a n) * b n) =
            (1 : ℝ) * 0 - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n))) := by
  first
  | exact _root_.helperForLemma_4_3_1_explicitImplicationFalseAtConcreteLimits
  | solve | apply _root_.helperForLemma_4_3_1_explicitImplicationFalseAtConcreteLimits <;> assumption

#print axioms recovered_26

lemma recovered_27
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n)) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
      Filter.atTop
      (nhds (A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) := by
  first
  | exact _root_.Real.tendsto_sum_range_mul_forwardDiff
  | exact _root_.Real.tendsto_sum_range_mul_forwardDiff (a := a) (b := b) (A := A) (B := B) (ha := ha) (hb := hb) (hconv := hconv)
  | solve | apply _root_.Real.tendsto_sum_range_mul_forwardDiff <;> assumption

#print axioms recovered_27

lemma recovered_28 {a R : ℝ}
    (hRpos : 0 < R) :
    Filter.Tendsto (fun x : ℝ => (x - a) / R)
      (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  first
  | exact _root_.Real.tendsto_affineToUnit_right
  | exact _root_.Real.tendsto_affineToUnit_right (a := a) (R := R) (hRpos := hRpos)
  | solve | apply _root_.Real.tendsto_affineToUnit_right <;> assumption

#print axioms recovered_28

lemma recovered_29 {a R : ℝ}
    (hRpos : 0 < R) :
    Filter.Tendsto (fun x : ℝ => (a - x) / R)
      (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
      (nhdsWithin 1 (Set.Iio 1)) := by
  first
  | exact _root_.Real.tendsto_affineToUnit_left
  | exact _root_.Real.tendsto_affineToUnit_left (a := a) (R := R) (hRpos := hRpos)
  | solve | apply _root_.Real.tendsto_affineToUnit_left <;> assumption

#print axioms recovered_29

lemma recovered_30 {a R : ℝ}
    (hRpos : 0 < R) (f : FormalPowerSeriesCenteredAt a) (x : ℝ) (n : ℕ) :
    f.coeff n * R ^ n * (((x - a) / R) ^ n) = f.coeff n * (x - a) ^ n := by
  first
  | exact _root_.helperForTheorem_4_3_1_termRewrite_right
  | exact _root_.helperForTheorem_4_3_1_termRewrite_right (a := a) (R := R) (hRpos := hRpos) (f := f) (x := x) (n := n)
  | solve | apply _root_.helperForTheorem_4_3_1_termRewrite_right <;> assumption

#print axioms recovered_30

lemma recovered_31 {a R : ℝ}
    (hRpos : 0 < R) (f : FormalPowerSeriesCenteredAt a) (x : ℝ) (n : ℕ) :
    f.coeff n * (-R) ^ n * (((a - x) / R) ^ n) = f.coeff n * (x - a) ^ n := by
  first
  | exact _root_.helperForTheorem_4_3_1_termRewrite_left
  | exact _root_.helperForTheorem_4_3_1_termRewrite_left (a := a) (R := R) (hRpos := hRpos) (f := f) (x := x) (n := n)
  | solve | apply _root_.helperForTheorem_4_3_1_termRewrite_left <;> assumption

#print axioms recovered_31

theorem FormalPowerSeriesCenteredAt.recovered_32 {a R : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < R)
    (hRadius : f.radiusOfConvergence = ENNReal.ofReal R) :
    (Summable (fun n : ℕ => f.coeff n * R ^ n) →
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n)
        (nhdsWithin (a + R) (Set.Ioo (a - R) (a + R)))
        (nhds (∑' n : ℕ, f.coeff n * R ^ n))) ∧
    (Summable (fun n : ℕ => f.coeff n * (-R) ^ n) →
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, f.coeff n * (x - a) ^ n)
        (nhdsWithin (a - R) (Set.Ioo (a - R) (a + R)))
        (nhds (∑' n : ℕ, f.coeff n * (-R) ^ n))) := by
  first
  | exact _root_.FormalPowerSeriesCenteredAt.abel_theorem
  | exact _root_.FormalPowerSeriesCenteredAt.abel_theorem (a := a) (R := R) (f := f) (hRpos := hRpos) (hRadius := hRadius)
  | solve | apply _root_.FormalPowerSeriesCenteredAt.abel_theorem <;> assumption

#print axioms FormalPowerSeriesCenteredAt.recovered_32

lemma recovered_33 (z₁ z₂ : ℂ) : z₁ * z₂ = z₂ * z₁ := by
  first
  | exact _root_.mul_comm
  | exact _root_.mul_comm (z₁ := z₁) (z₂ := z₂)
  | solve | apply _root_.mul_comm <;> assumption

#print axioms recovered_33

lemma recovered_34 (z₁ z₂ z₃ : ℂ) : (z₁ * z₂) * z₃ = z₁ * (z₂ * z₃) := by
  first
  | exact _root_.mul_assoc
  | exact _root_.mul_assoc (z₁ := z₁) (z₂ := z₂) (z₃ := z₃)
  | solve | apply _root_.mul_assoc <;> assumption

#print axioms recovered_34

lemma recovered_35 (z : ℂ) : z * (1 : ℂ) = z ∧ (1 : ℂ) * z = z := by
  first
  | exact _root_.complex_mul_one_and_one_mul
  | exact _root_.complex_mul_one_and_one_mul (z := z)
  | solve | apply _root_.complex_mul_one_and_one_mul <;> assumption

#print axioms recovered_35

lemma recovered_36 (z₁ z₂ z₃ : ℂ) :
    z₁ * (z₂ + z₃) = z₁ * z₂ + z₁ * z₃ := by
  first
  | exact _root_.mul_add
  | exact _root_.mul_add (z₁ := z₁) (z₂ := z₂) (z₃ := z₃)
  | solve | apply _root_.mul_add <;> assumption

#print axioms recovered_36

lemma recovered_37 (z₁ z₂ z₃ : ℂ) :
    (z₂ + z₃) * z₁ = z₂ * z₁ + z₃ * z₁ := by
  first
  | exact _root_.add_mul
  | exact _root_.add_mul (z₁ := z₁) (z₂ := z₂) (z₃ := z₃)
  | solve | apply _root_.add_mul <;> assumption

#print axioms recovered_37
end Section03
end Chap04



end Recovery_F_04be0eb276a4cf3317b40b7e
