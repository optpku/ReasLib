/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public section
noncomputable section
open Filter Topology

/-- The classical explicit acceleration weight, indexed from zero. -/
@[expose] def accelerationWeight (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

@[simp] theorem accelerationWeight_zero : accelerationWeight 0 = 1 := by
  norm_num [accelerationWeight]

theorem accelerationWeight_pos (k : ℕ) : 0 < accelerationWeight k := by
  unfold accelerationWeight
  positivity

theorem accelerationWeight_le_one (k : ℕ) : accelerationWeight k ≤ 1 := by
  unfold accelerationWeight
  apply (div_le_one₀ (by positivity)).mpr
  have h := Nat.cast_nonneg (α := ℝ) k
  linarith

/-- The explicit weights satisfy the estimate-sequence recurrence. -/
theorem accelerationWeight_recurrence (k : ℕ) :
    (1 - accelerationWeight (k+1)) / accelerationWeight (k+1)^2 ≤
      1 / accelerationWeight k^2 := by
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
  simp only [accelerationWeight, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((k : ℝ) + 2)]

theorem accelerationWeight_tendsto_zero : Tendsto accelerationWeight atTop (𝓝 0) := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 2)
  exact hn.const_div_atTop 2
