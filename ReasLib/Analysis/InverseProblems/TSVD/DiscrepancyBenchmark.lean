/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Benchmark
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic scale of the TSVD discrepancy benchmark

The benchmark has a root formula at positive sample sizes and tends to infinity as the sample size grows.
-/

public section

namespace TsvdDiscrepancy

open Filter
open scoped Topology
/-- For positive `b`, `c`, and `σ` with `1 < p + q`, the discrepancy benchmark
at a positive sample size is the `(p + q)`th root of the ratio of `b * c` to
`(p + q - 1) * (σ ^ 2 / n)`. -/
theorem indexBenchmark_eq_root {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hpq : 1 < p + q) (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) :
    indexBenchmark b c p q σ n =
      (b * c / ((p + q - 1) * (σ ^ 2 / (n : ℝ)))) ^ (1 / (p + q)) := by
  rw [indexBenchmark_def, indexConstant_def, Real.rpow_neg (by positivity)]
  rw [← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
  rw [div_div]

/-- The discrepancy benchmark tends to infinity with the sample size when
`b`, `c`, and `σ` are positive and `1 < p + q`. -/
theorem indexBenchmark_tendstoAtTop {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hpq : 1 < p + q) (hσ : 0 < σ) :
    Tendsto (indexBenchmark b c p q σ) atTop atTop := by
  have hδ : Tendsto (fun n : ℕ ↦ σ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (σ ^ 2)
  have hδpos : ∀ᶠ n : ℕ in atTop, σ ^ 2 / (n : ℝ) ∈ Set.Ioi 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 0 < σ ^ 2 / (n : ℝ)
    positivity
  have hδgt := tendsto_nhdsWithin_iff.mpr ⟨hδ, hδpos⟩
  have hexp : -(1 / (p + q)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (by linarith))
  have hpow := (tendsto_rpow_neg_nhdsGT_zero hexp).comp hδgt
  have hconst : 0 < indexConstant b c p q := by
    rw [indexConstant_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  change Tendsto (fun n ↦ indexBenchmark b c p q σ n) atTop atTop
  simp_rw [indexBenchmark_def]
  exact hpow.const_mul_atTop hconst

end TsvdDiscrepancy
