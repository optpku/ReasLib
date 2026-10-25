/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.NormNum

@[expose] public section

/-- The reciprocal of a nonzero natural number belongs to the closed real unit interval. -/
lemma one_div_mem_Icc_zero_one_of_nat_pos (n : ℕ) (hn : n ≠ 0) :
    ((1 : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos_nat : 0 < n := Nat.pos_of_ne_zero hn
  have hpos_real : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hpos_nat
  have hle_nat : (1 : ℕ) ≤ n := Nat.succ_le_iff.mpr hpos_nat
  have hle_real : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle_nat
  have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    exact one_div_nonneg.mpr (le_of_lt hpos_real)
  have hle_one : (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) := by
    exact (div_le_one hpos_real).2 hle_real
  exact ⟨hnonneg, hle_one⟩

end
