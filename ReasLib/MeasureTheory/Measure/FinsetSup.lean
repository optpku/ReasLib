/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Upper-level sets of finite maxima

The measure of an upper-level set of a nonempty finite maximum is bounded
by the sum of the measures of the corresponding upper-level sets.
-/

public section

open Set
open scoped BigOperators

namespace MeasureTheory

/-- The measure of the event that a nonempty finite maximum reaches a threshold
is at most the sum of the measures of the events that each member reaches it. -/
theorem measure_finset_sup_ge_le_sum {ι Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α]
    {μ : Measure Ω} {X : ι → Ω → α} {u : α} {s : Finset ι} (hs : s.Nonempty) :
    μ {ω | u ≤ s.sup' hs (fun i => X i ω)} ≤ ∑ i ∈ s, μ {ω | u ≤ X i ω} := by
  have h_subset : {ω | u ≤ s.sup' hs (fun i => X i ω)} ⊆ ⋃ i ∈ s, {ω | u ≤ X i ω} := by
    intro ω hω
    obtain ⟨i, hi, hui⟩ := (Finset.le_sup'_iff hs).mp hω
    exact mem_iUnion₂.mpr ⟨i, hi, hui⟩
  calc μ {ω | u ≤ s.sup' hs (fun i => X i ω)}
    _ ≤ μ (⋃ i ∈ s, {ω | u ≤ X i ω}) := measure_mono h_subset
    _ ≤ ∑ i ∈ s, μ {ω | u ≤ X i ω} := measure_biUnion_finset_le s _

end MeasureTheory
