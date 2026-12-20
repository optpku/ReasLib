/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Order.CompleteLattice.Finset

/-!
# Unit indicators in real `Lp`

For a finite measure, measurable sets have unit indicators in real `Lp`.
They are extended by zero on nonmeasurable sets and are additive on disjoint
measurable unions, with unconditional convergence for `1 ≤ p < ∞`.
-/

public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology symmDiff

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (p : ENNReal)

/-- Indicators of measurable sets, extended by zero on nonmeasurable sets. -/
@[expose] def unitIndicator (s : Set α) : Lp ℝ p μ := by
  classical
  exact if hs : MeasurableSet s then indicatorConstLp p hs (measure_ne_top μ s) 1 else 0

/-- On a measurable set, the unit indicator agrees with the constant-one indicator in `Lp`. -/
lemma unitIndicator_of_measurable {s : Set α} (hs : MeasurableSet s) :
    unitIndicator μ p s = indicatorConstLp p hs (measure_ne_top μ s) 1 := by
  simp only [unitIndicator, dite_eq_left hs]

/-- The unit indicator of the empty set is zero in `Lp`. -/
@[simp] lemma unitIndicator_empty : unitIndicator μ p ∅ = 0 := by
  rw [unitIndicator_of_measurable μ p MeasurableSet.empty, indicatorConstLp_empty]

/-- The unit indicator of a disjoint union of two measurable sets is the sum
of their unit indicators in `Lp`. -/
lemma unitIndicator_union {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) : unitIndicator μ p (s ∪ t) = unitIndicator μ p s + unitIndicator μ p t := by
  simp only [unitIndicator_of_measurable μ p (hs.union ht), unitIndicator_of_measurable μ p hs,
    unitIndicator_of_measurable μ p ht]
  exact indicatorConstLp_disjoint_union hs ht (measure_ne_top μ s) (measure_ne_top μ t) hd 1

/-- The unit indicator of a finite union of pairwise disjoint measurable sets
is the sum of their unit indicators in `Lp`. -/
lemma unitIndicator_finset_biUnion {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) (F : Finset ℕ) :
    unitIndicator μ p (⋃ n ∈ F, s n) = ∑ n ∈ F, unitIndicator μ p (s n) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert n F hn ih =>
    have hF : MeasurableSet (⋃ m ∈ F, s m) :=
      MeasurableSet.iUnion (fun m ↦ MeasurableSet.iUnion (fun _ ↦ hs m))
    rw [Finset.set_biUnion_insert, unitIndicator_union μ p (hs n) hF]
    · rw [ih, Finset.sum_insert hn]
    · apply disjoint_iUnion₂_right.mpr
      intro m hm
      exact hd (ne_of_mem_of_not_mem hm hn).symm

variable [Fact (1 ≤ p)]

/-- For `1 ≤ p < ∞`, the unit indicators of pairwise disjoint measurable sets
sum unconditionally in `Lp` to the unit indicator of their union. Continuous
linear functionals preserve this sum. -/
lemma hasSum_unitIndicator {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) (hp : p ≠ ∞) :
    HasSum (fun n ↦ unitIndicator μ p (s n)) (unitIndicator μ p (⋃ n, s n)) := by
  classical
  let U : Finset ℕ → Set α := fun F ↦ ⋃ n ∈ F, s n
  let S : Set α := ⋃ n, s n
  have hU : ∀ F, MeasurableSet (U F) := fun F ↦
    MeasurableSet.iUnion (fun n ↦ MeasurableSet.iUnion (fun _ ↦ hs n))
  have hS : MeasurableSet S := MeasurableSet.iUnion hs
  have hUS : ∀ F, U F ⊆ S := fun F ↦ iUnion₂_subset_iUnion _ _
  have hmono : Monotone U := fun _ _ h ↦ biUnion_subset_biUnion_left h
  have hi : ⋂ F : Finset ℕ, S \ U F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxS := (mem_iInter.mp hx ∅).1
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxS
    have hx' := (mem_iInter.mp hx {n}).2
    exact hx' (mem_iUnion₂.mpr ⟨n, Finset.mem_singleton_self n, hxn⟩)
  have htail : Tendsto (fun F : Finset ℕ ↦ μ (S \ U F)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun F ↦ (hS.diff (hU F)).nullMeasurableSet)
      (fun F G hFG x hx ↦ ⟨hx.1, fun hxF ↦ hx.2 (hmono hFG hxF)⟩)
      ⟨∅, measure_ne_top μ _⟩
    simpa only [Function.comp_def, hi, measure_empty] using h
  have hsymm : ∀ F, U F ∆ S = S \ U F := fun F ↦ symmDiff_of_le (hUS F)
  have hlim := tendsto_indicatorConstLp_set (μ := μ) (p := p) (c := (1 : ℝ))
    (ht := hU) (hs := hS) (hμt := fun F ↦ measure_ne_top μ (U F))
    (hμs := measure_ne_top μ S) hp (by simpa only [hsymm] using htail)
  change Tendsto (fun F : Finset ℕ ↦ ∑ n ∈ F, unitIndicator μ p (s n)) atTop _
  convert hlim using 1
  · funext F
    rw [← unitIndicator_finset_biUnion μ p hs hd]
    exact unitIndicator_of_measurable μ p (hU F)
  · congr 1
    exact unitIndicator_of_measurable μ p hS

end MeasureTheory.Lp
