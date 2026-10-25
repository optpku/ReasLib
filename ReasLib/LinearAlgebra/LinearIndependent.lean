/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Real.Basic

@[expose] public section

/-- A dependent finite family in a real module has a vanishing linear combination
with a strictly positive coefficient at an index in the given finite support. -/
theorem exists_sum_smul_eq_zero_pos_of_not_linearIndepOn
    {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (s : Finset ι)
    (hs_dep : ¬ LinearIndepOn ℝ v (s : Set ι)) :
    ∃ d : ι → ℝ, s.sum (fun i ↦ d i • v i) = 0 ∧ ∃ i ∈ s, 0 < d i := by
  rcases (not_linearIndepOn_finset_iff).mp hs_dep with ⟨d, hd_sum, i, hi, hdi_ne⟩
  by_cases hdi_pos : 0 < d i
  · -- The initial dependence already points in a positive direction.
    exact ⟨d, hd_sum, i, hi, hdi_pos⟩
  · -- Otherwise negate the relation so that the chosen nonzero coefficient becomes positive.
    refine ⟨fun j ↦ -d j, ?_, i, hi, ?_⟩
    · simpa [neg_smul] using congrArg Neg.neg hd_sum
    · have hdi_neg : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdi_pos) hdi_ne
      simpa using neg_pos.mpr hdi_neg
