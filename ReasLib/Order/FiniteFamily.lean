/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin

/-!
# Bounds for finite families in linear orders

A finite family of positive elements admits a common positive lower bound that is
also below or equal to a prescribed positive element. In a complete linear order,
the supremum of a nonempty finite family is strictly below a bound if every member
is strictly below that bound.
-/

public section

universe u v

namespace Finite

/-- A finite family of positive elements in a linear order has a common positive
lower bound below any prescribed positive bound. -/
theorem exists_pos_le {ι : Type u} [Finite ι] {α : Type v} [LinearOrder α] [Zero α]
    (bound : α) (threshold : ι → α) (hbound : 0 < bound)
    (hthreshold : ∀ i, 0 < threshold i) :
    ∃ x, 0 < x ∧ x ≤ bound ∧ ∀ i, x ≤ threshold i := by
  classical
  by_cases hι : Nonempty ι
  · letI : Fintype ι := Fintype.ofFinite ι
    have hUniv : (Finset.univ : Finset ι).Nonempty := by
      obtain ⟨i⟩ := hι
      exact ⟨i, Finset.mem_univ i⟩
    let lower : α := Finset.univ.inf' hUniv threshold
    have hlowerPos : 0 < lower := by
      dsimp only [lower]
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hthreshold i
    refine ⟨min bound lower, lt_min hbound hlowerPos, min_le_left _ _, ?_⟩
    intro i
    exact (min_le_right bound lower).trans
      (Finset.inf'_le threshold (Finset.mem_univ i))
  · exact ⟨bound, hbound, le_rfl, fun i ↦ (hι ⟨i⟩).elim⟩

end Finite

/-- In a complete linear order, the supremum of a positive-length finite family lies
strictly below `r` if each member lies strictly below `r`. -/
theorem iSup_lt_of_forall_lt_fin {α : Type*} [CompleteLinearOrder α]
    {m : Nat} {a : Fin m → α} {r : α} (hm : 0 < m) (h : ∀ i, a i < r) : iSup a < r := by
  have hn : (Set.range a).Nonempty := ⟨a ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := hn.csSup_mem (Set.finite_range a)
  rw [← sSup_range, ← hi]
  exact h i
