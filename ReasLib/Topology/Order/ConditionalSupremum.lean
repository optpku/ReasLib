/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2024 Kei Tsukamoto. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Kei Tsukamoto, Kazumi Kasaura, Naoto Onda, Sho sonoda, Yuma Mizuno, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Order.IsLUB

/-!
# Conditional suprema and closure

In a conditionally complete lattice with an order-closed topology, the supremum of a bounded-above
set bounds its closure, and taking the closure preserves its supremum when the set is nonempty.
For real-valued functions attaining zero on a set, the nested membership supremum equals the
supremum over the subtype.
-/

public section

universe v

/-- Every point in the closure of a bounded-above set lies below the supremum of the set. -/
lemma closure_mem_le_sSup {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {s : Set E} (hs' : BddAbove s) {b : E} (hb : b ∈ closure s) :
  b ≤ sSup s := by
  have h : sSup s ∈ upperBounds (closure s) := by
    rw [upperBounds_closure]
    exact fun _ hx ↦ le_csSup hs' hx
  exact h hb

/-- A nonempty bounded-above set has the same supremum as its closure. -/
lemma sSup_eq_closure_sSup {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {s : Set E} (hs : s.Nonempty) (hs' : BddAbove s) :
  sSup s = sSup (closure s) := by
  have h : IsLUB (closure s) (sSup s) :=
    (isLUB_iff_of_subset_of_subset_closure subset_closure (fun _ hx ↦ hx)).mp (isLUB_csSup hs hs')
  exact (h.csSup_eq (hs.mono subset_closure)).symm

/-- If a real-valued function attains zero on a nonempty set, its nested membership supremum
equals the supremum over the subtype. If its range on the set is unbounded above, both suprema
are zero. -/
lemma biSup_eq_iSup_subtype_real {A : Type*} {s : Set A} {f : A → ℝ}
    (hne : s.Nonempty) (hzero : ∃ t ∈ s, f t = 0) :
    ⨆ t ∈ s, f t = ⨆ (t : ↥s), f t.1 := by
  obtain ⟨t₀, ht₀⟩ := hne
  by_cases hbdd : BddAbove (f '' s)
  · have hbdd_subtype : BddAbove (Set.range (fun (u : ↥s) => f u.1)) := by
      rw [← Set.image_eq_range]
      exact hbdd
    have h_empty : sSup (∅ : Set ℝ) ≤ ⨆ t : ↥s, f t.1 := by
      obtain ⟨t, ht, hft⟩ := hzero
      rw [Real.sSup_empty, ← hft]
      exact le_ciSup hbdd_subtype ⟨t, ht⟩
    exact (ciSup_subtype_fun hbdd_subtype h_empty).symm
  · -- Unbounded case: both sides are 0 for ℝ
    have hbdd_subtype : ¬ BddAbove (Set.range (fun (u : ↥s) => f u.1)) := by
      intro ⟨M, hM⟩
      apply hbdd
      use M
      rintro _ ⟨t, ht, rfl⟩
      exact hM ⟨⟨t, ht⟩, rfl⟩
    have hbdd_biSup : ¬ BddAbove (Set.range (fun t => ⨆ (_ : t ∈ s), f t)) := by
      intro ⟨M, hM⟩
      apply hbdd
      use M
      rintro _ ⟨t, ht, rfl⟩
      have := hM ⟨t, rfl⟩
      simp only [ciSup_pos ht] at this
      exact this
    rw [Real.iSup_of_not_bddAbove hbdd_biSup]
    rw [Real.iSup_of_not_bddAbove hbdd_subtype]
