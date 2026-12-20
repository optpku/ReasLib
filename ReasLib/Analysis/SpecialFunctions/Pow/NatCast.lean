/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Complex powers along the positive integers. -/

public section
open Filter Topology

namespace Complex

/-- Decay of natural powers with a fixed complex exponent of negative real part. -/
theorem tendsto_natCast_cpow_zero_of_neg_re {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_natCast_cpow_of_re_ne_zero _ hw.ne]
  simpa only [Function.comp_def, neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp tendsto_natCast_atTop_atTop

/-- The boundary term in Abel summation tends to zero for `1 < re s`. -/
theorem tendsto_natCast_cpow_one_sub {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ (1 - s)) atTop (𝓝 0) :=
  tendsto_natCast_cpow_zero_of_neg_re (by simpa using sub_neg.mpr hs)

theorem tendsto_inv_natCast_cpow {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  simp_rw [← cpow_neg]
  exact tendsto_natCast_cpow_zero_of_neg_re (by simpa using hs)

end Complex

/-- `1 / (n : ℂ) ^ s` rewrites to `(n : ℂ) ^ (-s)` away from `n = 0`. -/
theorem one_div_natCast_cpow_eq_ite_cpow_neg (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    1 / (n : ℂ) ^ s = if n = 0 then 0 else (n : ℂ) ^ (-s) := by
  by_cases h : n = 0
  · simp [h, Complex.zero_cpow hs]
  · simp [h, one_div, Complex.cpow_neg]
