/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark

/-!
# Balance point for the optimal TSVD truncation profile

A negative power of the normalized noise-to-signal ratio equals the real
profile whose natural floor gives the TSVD truncation benchmark.
-/

public section

namespace TsvdEstimation
/-- For positive amplitudes `b` and `c` and positive sample size `n`, the
negative real power of the normalized noise-to-signal ratio equals the
real profile whose floor is the optimal TSVD truncation benchmark. -/
theorem balancePoint_eq_optimalIndexProfile (b c p q σ : ℝ) {n : ℕ} (hn : 0 < n)
    (hb : 0 < b) (hc : 0 < c) :
    (((1 / (b * c)) * (σ ^ 2 / (n : ℝ))) ^ (-(1 / (p + q)))) =
      optimalIndexProfile b c p q σ n := by
  rw [optimalIndexProfile_def,
    Real.mul_rpow (div_pos one_pos (mul_pos hb hc)).le
      (div_nonneg (sq_nonneg σ) (Nat.cast_pos.mpr hn).le),
    Real.rpow_neg_eq_inv_rpow, one_div, inv_inv]

end TsvdEstimation
