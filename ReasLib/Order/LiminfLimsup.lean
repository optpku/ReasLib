/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.LiminfLimsup
public import ReasLib.Data.Set.MonotoneSequence

/-!
# The cofinite limsup along a finite exhaustion

For a family in a complete lattice, the supremum over the complement of a discarded
set decreases as that set grows. Any finite set of indices is contained in some
stage of an increasing exhaustion. Consequently, the cofinite limsup is the
infimum of the complementary suprema along any increasing exhaustion by finite sets.
-/

public section

universe u v

variable {ι : Type u} {α : Type v} [CompleteLattice α]

/-- Enlarging a discarded set decreases the supremum of a family over its complement. -/
theorem biSup_compl_le_biSup_compl (f : ι → α) {s t : Set ι} (hst : s ⊆ t) :
    (⨆ i ∈ tᶜ, f i) ≤ ⨆ i ∈ sᶜ, f i := by
  -- Any index outside `t` is also outside `s`.
  refine iSup_le fun i ↦ ?_
  refine iSup_le fun hit ↦ ?_
  refine le_iSup_of_le i ?_
  refine le_iSup_of_le ?_ le_rfl
  exact fun his ↦ hit (hst his)

/-- For a monotone exhaustive sequence of sets, the infimum of the complementary suprema
is bounded above by the supremum outside any finite set. -/
theorem iInf_biSup_compl_le_of_finite (f : ι → α) {J : ℕ → Set ι}
    {s : Set ι} (hs : s.Finite) (hJ_mono : Monotone J)
    (hJ_iUnion : (⋃ n, J n) = Set.univ) :
    (⨅ n : ℕ, ⨆ i ∈ (J n)ᶜ, f i) ≤ ⨆ i ∈ sᶜ, f i := by
  -- Choose a stage containing the whole finite set, then compare complements antitonically.
  obtain ⟨N, hsN⟩ := hs.subset_exhaustion_stage hJ_mono hJ_iUnion
  refine le_trans (iInf_le_of_le N le_rfl) ?_
  exact biSup_compl_le_biSup_compl f hsN

/-- In a complete lattice, the cofinite limsup is the infimum of the complementary suprema
along any monotone sequence of finite sets whose union is the whole index type. -/
theorem Filter.limsup_cofinite_eq_iInf_of_monotone_exhaustion (f : ι → α)
    (J : ℕ → Set ι) (hJ_finite : ∀ n, (J n).Finite) (hJ_mono : Monotone J)
    (hJ_iUnion : (⋃ n, J n) = Set.univ) :
    Filter.limsup f Filter.cofinite = ⨅ n : ℕ, ⨆ i ∈ (J n)ᶜ, f i := by
  rw [Filter.hasBasis_cofinite.limsup_eq_iInf_iSup]
  refine le_antisymm ?_ ?_
  · -- Each finite stage already appears among the defining tail terms.
    refine le_iInf fun n ↦ ?_
    exact iInf_le_of_le (J n) (iInf_le_of_le (hJ_finite n) le_rfl)
  · -- Every finite discarded set is contained in some exhaustion stage.
    refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
    exact iInf_biSup_compl_le_of_finite f hs hJ_mono hJ_iUnion
