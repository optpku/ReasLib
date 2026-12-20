/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.PSeries

/-!
# Strict real p-series tails

This file gives the successor equation, lower bound, and convergence to zero for the strict tail of a real p-series.
-/

public section

namespace Real

open Filter
open scoped Topology
/-- The real p-series tail of exponent `-r` over the natural indices strictly greater
than the cutoff `m`. -/
@[expose] noncomputable def rpowTail (r : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-r)

/-- The strict real p-series tail is summable at every cutoff when `1 < r`. -/
theorem rpowTail_summable {r : ℝ} (hr : 1 < r) (m : ℕ) :
    Summable (fun k : ℕ ↦ ((k + m + 1 : ℕ) : ℝ) ^ (-r)) := by
  simpa only [Nat.add_assoc] using
    (summable_nat_add_iff (m + 1)).2 (Real.summable_nat_rpow.2 (by linarith : -r < -1))

/-- For `1 < r`, the strict tail at `m` splits into its term at `m + 1` and the
strict tail at the next cutoff. -/
theorem rpowTail_succ (r : ℝ) (hr : 1 < r) (m : ℕ) :
    rpowTail r m = ((m : ℝ) + 1) ^ (-r) + rpowTail r (m + 1) := by
  have h := (rpowTail_summable hr m).tsum_eq_zero_add
  simpa only [rpowTail, Nat.zero_add, Nat.cast_add, Nat.cast_one,
    Nat.add_right_comm _ 1 m, add_assoc] using h

/-- For `1 < r`, the strict tail at `m` is bounded below by the integral of
`x ^ (-r)` from `m + 1` to infinity. -/
theorem rpowTail_lower {r : ℝ} (hr : 1 < r) (m : ℕ) :
    ((m : ℝ) + 1) ^ (1 - r) / (r - 1) ≤ rpowTail r m := by
  have h := (Real.tsum_nat_add_succ_rpow_bounds hr (Nat.succ_pos m)).1
  rw [rpowTail_succ r hr m]
  change (↑(m + 1) : ℝ) ^ (1 - r) / (r - 1) - (↑(m + 1) : ℝ) ^ (-r) ≤
    rpowTail r (m + 1) at h
  simpa only [Nat.cast_add, Nat.cast_one] using (sub_le_iff_le_add.1 h).trans_eq (add_comm _ _)

/-- For `1 < r`, the strict real p-series tail is positive at every cutoff. -/
theorem rpowTail_pos {r : ℝ} (hr : 1 < r) (m : ℕ) : 0 < rpowTail r m :=
  lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos (by positivity) _) (by linarith))
    (rpowTail_lower hr m)

/-- For `1 < r`, the strict real p-series tail tends to zero as the cutoff grows. -/
theorem rpowTail_tendsto_zero {r : ℝ} (_hr : 1 < r) :
    Tendsto (rpowTail r) atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-r)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.add_assoc] using
    (_root_.tendsto_sum_nat_add (fun k : ℕ ↦ (k : ℝ) ^ (-r))).comp (tendsto_add_atTop_nat 1)

end Real
