/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Supremum and reciprocal infimum on the positive reals

For a set of strictly positive real numbers, the infimum of the
reciprocals equals the reciprocal of the supremum. Both sides are
zero when the set is empty or unbounded above, using the real
supremum and inverse conventions.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 6.2.1.
-/

public section

namespace Real

/-- The infimum of the reciprocals of a set of strictly positive reals is the reciprocal of
its supremum. Both sides are zero for an empty or unbounded set. -/
theorem sInf_inv_image_eq_inv_sSup_of_pos
    {S : Set ℝ}
    (hSpos : ∀ ⦃t : ℝ⦄, t ∈ S → 0 < t) :
    sInf (Inv.inv '' S) = (sSup S)⁻¹ := by
  by_cases hSempty : S = ∅
  · -- The empty-set case is the default `0 = 0` convention for `ℝ`.
    simp [hSempty, Real.sInf_empty, Real.sSup_empty]
  have hSnonempty : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hSempty
  by_cases hSbdd : BddAbove S
  · have hInv_bddBelow : BddBelow (Inv.inv '' S) := by
      refine ⟨0, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      exact inv_nonneg.mpr (hSpos ht).le
    have hInv_nonempty : (Inv.inv '' S).Nonempty := by
      rcases hSnonempty with ⟨t, ht⟩
      exact ⟨t⁻¹, ⟨t, ht, rfl⟩⟩
    have hSup_pos : 0 < sSup S := by
      rcases hSnonempty with ⟨t, ht⟩
      exact lt_of_lt_of_le (hSpos ht) (le_csSup hSbdd ht)
    apply le_antisymm
    · -- Any lower bound on the inverse image yields an upper bound on the original set.
      rw [csInf_le_iff hInv_bddBelow hInv_nonempty]
      intro b hb
      by_cases hb_nonpos : b ≤ 0
      · exact hb_nonpos.trans (inv_nonneg.mpr hSup_pos.le)
      · have hb_pos : 0 < b := lt_of_not_ge hb_nonpos
        have hUpper : ∀ t ∈ S, t ≤ b⁻¹ := by
          intro t ht
          exact (le_inv_comm₀ hb_pos (hSpos ht)).1 (hb ⟨t, ht, rfl⟩)
        exact (le_inv_comm₀ hSup_pos hb_pos).1 (csSup_le hSnonempty hUpper)
    · -- The inverse of the supremum is itself a lower bound of the inverse image.
      rw [le_csInf_iff hInv_bddBelow hInv_nonempty]
      intro y hy
      rcases hy with ⟨t, ht, rfl⟩
      exact (inv_le_inv₀ hSup_pos (hSpos ht)).2 (le_csSup hSbdd ht)
  have hInv_bddBelow : BddBelow (Inv.inv '' S) := by
    refine ⟨0, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact inv_nonneg.mpr (hSpos ht).le
  have hInv_nonempty : (Inv.inv '' S).Nonempty := by
    rcases hSnonempty with ⟨t, ht⟩
    exact ⟨t⁻¹, ⟨t, ht, rfl⟩⟩
  have hInf_nonneg : 0 ≤ sInf (Inv.inv '' S) := by
    -- Every inverse image point is nonnegative because the source set is positive.
    exact le_csInf hInv_nonempty fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      exact inv_nonneg.mpr (hSpos ht).le
  have hInf_not_pos : ¬ 0 < sInf (Inv.inv '' S) := by
    intro hInf_pos
    have hlarge :
        ∃ t ∈ S, (sInf (Inv.inv '' S))⁻¹ < t := by
      by_contra hcontra
      apply hSbdd
      refine ⟨(sInf (Inv.inv '' S))⁻¹, ?_⟩
      intro t ht
      by_contra ht_bound
      exact hcontra ⟨t, ht, lt_of_not_ge ht_bound⟩
    rcases hlarge with ⟨t, htS, ht_large⟩
    have ht_pos : 0 < t := hSpos htS
    have htInv_lt : t⁻¹ < sInf (Inv.inv '' S) := by
      exact (inv_lt_comm₀ hInf_pos ht_pos).1 ht_large
    exact (not_lt_of_ge (csInf_le hInv_bddBelow ⟨t, htS, rfl⟩)) htInv_lt
  have hInf_zero : sInf (Inv.inv '' S) = 0 := by
    exact le_antisymm (le_of_not_gt hInf_not_pos) hInf_nonneg
  simpa only [Real.sSup_of_not_bddAbove hSbdd, inv_zero] using hInf_zero

end Real
