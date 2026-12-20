/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import ReasLib.Combinatorics.Multinomial

/-!
# Multinomial counts

Counting the outcomes in a finite family of independent categorical trials with
a common mass function gives the multinomial law. The probability of a count
vector with total equal to the number of trials is its multinomial coefficient
times the product of the category masses raised to their respective counts.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory
open scoped BigOperators

universe u

variable {Ω : Type u} {m n : ℕ}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace ProbabilityTheory

/-- The joint law of the sampled word is the finite product measure of
the common marginal law `p`. -/
private theorem sampleVecMap_eq_productMeasure
    (p : PMF (Fin m)) (X : Fin n → Ω → Fin m) (h_indep : iIndepFun X μ)
    (h_law : ∀ i, HasLaw (X i) p.toMeasure μ) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : Fin n ↦ p.toMeasure) := by
  -- Proof comment: independence identifies the pushforward joint law with the product of the
  -- coordinate laws, and the common-law assumption replaces every marginal by `p.toMeasure`.
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h_law i).aemeasurable).1 h_indep]
  congr 1
  funext i
  exact (h_law i).map_eq

/-- A single word has the expected iid product mass. -/
private theorem sampleVecPointMass_eq_prod
    (p : PMF (Fin m)) (X : Fin n → Ω → Fin m) (h_indep : iIndepFun X μ)
    (h_law : ∀ i, HasLaw (X i) p.toMeasure μ) (x : Fin n → Fin m) :
    μ.map (fun ω i ↦ X i ω) ({x} : Set (Fin n → Fin m)) = ∏ j, p (x j) := by
  -- Proof comment: evaluate the pushforward measure on the singleton `{x}` and use the product
  -- measure formula for singleton rectangles.
  rw [sampleVecMap_eq_productMeasure p X h_indep h_law, Measure.pi_singleton]
  simp

/-- If a word has histogram `k`, then its iid product weight depends
only on `k`. -/
private theorem sampleWordWeight_eq_prodPow_of_tupleCount_eq
    (p : PMF (Fin m)) (x : Fin n → Fin m) (k : Fin m → ℕ) (hx : Fin.wordHistogram x = k) :
    ∏ j, p (x j) = ∏ i, (p i) ^ k i := by
  -- Proof comment: rewrite the word weight as the product over the multiset of letters, then group
  -- equal letters together and replace their multiplicities by the prescribed histogram `k`.
  have hcount : ∀ i, (List.ofFn x).count i = k i := by
    intro i
    rw [← Fin.wordHistogram_eq_listCount x i, hx]
  calc
    ∏ j, p (x j) = (List.ofFn fun j ↦ p (x j)).prod := by
      simpa using (Fin.prod_ofFn fun j ↦ p (x j)).symm
    _ = ((List.ofFn x).map p).prod := by
      congr
      apply List.ext_getElem <;> simp [List.length_ofFn, List.getElem_ofFn]
    _ = ∏ i ∈ (List.ofFn x).toFinset, p i ^ (List.ofFn x).count i := by
      simpa using (Finset.prod_multiset_map_count (List.ofFn x : Multiset (Fin m)) p)
    _ = ∏ i, p i ^ (List.ofFn x).count i := by
      refine Finset.prod_subset (by simp) ?_
      intro i _ hi
      have hi' : i ∉ List.ofFn x := by
        simpa using hi
      simp [List.count_eq_zero_of_not_mem hi']
    _ = ∏ i, (p i) ^ k i := by
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [hcount i]

/-- If `X : Fin n → Ω → Fin m` is an independent family with common law `p`,
then the count vector `ω ↦ (fun i ↦ #{j | X j ω = i})` has multinomial point mass
`Nat.multinomial Finset.univ k * ∏ i, p i ^ k i` at every
`k ∈ Finset.piAntidiag Finset.univ n`. -/
theorem measure_multinomialCount_eq
    (p : PMF (Fin m)) (X : Fin n → Ω → Fin m) (h_indep : iIndepFun X μ)
    (h_law : ∀ i, HasLaw (X i) p.toMeasure μ) (k : Fin m → ℕ)
    (hk : k ∈ Finset.piAntidiag Finset.univ n) :
    μ (multinomialCount X ⁻¹' {k}) =
      (Nat.multinomial Finset.univ k : ENNReal) * (∏ i, (p i) ^ k i) := by
  classical
  let sampleVec : Ω → Fin n → Fin m := fun ω j ↦ X j ω
  let fiber : Set (Fin n → Fin m) := {x | Fin.wordHistogram x = k}
  let words : Finset (Fin n → Fin m) := (Set.toFinite fiber).toFinset
  have words_eq : (words : Set (Fin n → Fin m)) = fiber := (Set.toFinite fiber).coe_toFinset
  have hk_sum : ∑ i, k i = n := (Finset.mem_piAntidiag.mp hk).1
  have hcard : words.card = Nat.multinomial Finset.univ k := by
    calc
      words.card = Nat.card fiber := (Set.ncard_eq_toFinset_card fiber (Set.toFinite fiber)).symm
      _ = Nat.multinomial Finset.univ k := Fin.card_wordHistogram_fiber k hk_sum
  -- The count event is the preimage of the deterministic histogram fiber under the sampled word.
  change μ (sampleVec ⁻¹' fiber) = _
  calc
    μ (sampleVec ⁻¹' fiber) = (μ.map sampleVec) fiber := by
      rw [Measure.map_apply_of_aemeasurable
        (AEMeasurable.of_eval (f := sampleVec) fun i ↦ (h_law i).aemeasurable)
        (Set.toFinite fiber).measurableSet]
    _ = ∑ x ∈ words, (μ.map sampleVec) {x} := by
      rw [← words_eq]
      exact sum_measure_singleton.symm
    _ = ∑ _x ∈ words, ∏ i, (p i) ^ k i := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_hist : Fin.wordHistogram x = k := by
        change x ∈ fiber
        rw [← words_eq]
        exact hx
      exact (sampleVecPointMass_eq_prod p X h_indep h_law x).trans
        (sampleWordWeight_eq_prodPow_of_tupleCount_eq p x k hx_hist)
    _ = (Nat.multinomial Finset.univ k : ENNReal) * ∏ i, (p i) ^ k i := by
      simp [nsmul_eq_mul, hcard]

end ProbabilityTheory

open ProbabilityTheory

/-- For independent samples with common law `p.toMeasure`, the multinomial point-mass
formula applies to every count vector whose entries sum to the sample size `n`. -/
theorem multinomialCount_preimage_singleton_eq_multinomial_of_sum_eq
    (p : PMF (Fin m)) (X : Fin n → Ω → Fin m) (h_indep : iIndepFun X μ)
    (h_law : ∀ i, HasLaw (X i) p.toMeasure μ) (k : Fin m → ℕ) (hk : ∑ i, k i = n) :
    μ (multinomialCount X ⁻¹' {k}) =
      (Nat.multinomial Finset.univ k : ENNReal) * (∏ i, (p i) ^ k i) := by
  exact ProbabilityTheory.measure_multinomialCount_eq p X h_indep h_law k
    (Finset.mem_piAntidiag.mpr ⟨hk, fun i _ ↦ Finset.mem_univ i⟩)
