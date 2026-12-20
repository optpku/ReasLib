/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang, ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.PSeries.Tail
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Ring

/-!
# Asymptotics of real p-series tails

This file gives the leading asymptotic term of the strict tail of a real p-series.
-/

public section

namespace Real

open Filter Asymptotics
open scoped Topology

/-- For `q > 1`, the sum of `k ^ (-q)` over `k > m` is asymptotically
equivalent to `m ^ (1 - q) / (q - 1)` as `m` tends to infinity. -/
theorem rpowTail_isEquivalent {q : ℝ} (hq : 1 < q) :
    Asymptotics.IsEquivalent atTop (rpowTail q)
      (fun m ↦ (m : ℝ) ^ (1 - q) / (q - 1)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht : Tendsto (fun m : ℕ ↦
      ((∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) / (m : ℝ) ^ (1 - q)) * (q - 1))
      atTop (𝓝 1) := by
    simpa only [one_div_mul_cancel (by linarith : q - 1 ≠ 0)] using
      (tendsto_tsum_nat_add_succ_rpow_div hq).mul_const (q - 1)
  convert ht using 1
  funext m
  dsimp [rpowTail]
  rw [div_div_eq_mul_div]
  ring

end Real
