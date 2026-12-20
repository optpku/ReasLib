/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk
public import ReasLib.Analysis.InverseProblems.Tikhonov.Benchmark
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Asymptotics
import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-parameter asymptotics of Tikhonov power-law risk

The power-law bias factor and spectral variance moment have kernel-integral
limits after power normalization. At the critical bias exponent the
normalization is logarithmic, and in the saturated regime the bias factor
tends to the squared spectral source term.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace TikhonovEstimation.PowerRisk

/-- The squared spectral source term is strictly positive when the coefficient
scale `b` and spectral scale `c` are positive and `2 * p - q < -1`. -/
lemma source_pos {b c p q : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 2 * p - q < -1) :
    0 < scalarSourceNormSq b c p q := by
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * p - q)) := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_nat_rpow.2 hs).comp_injective Nat.succ_injective
  apply mul_pos (div_pos hb (sq_pos_of_pos hc))
  exact hsum.tsum_pos (fun k ↦ Real.rpow_nonneg (by positivity) _) 0 (by simp)

/-- The order-`j` bias factor is the kernel series at parameter `x / c` and
numerator exponent `2 * p - q`, multiplied by `b / c ^ 2`. -/
@[expose] def biasFactor (b c p q : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (b / c ^ 2) * KernelMoment.series p j (2 * p - q) (x / c)

/-- The power-normalized order-`j` bias coefficient is the kernel integral at
numerator exponent `2 * p - q`, scaled by `b * c ^ (-(q - 1) / p)`. -/
@[expose] def biasConstant (b c p q : ℝ) (j : ℕ) : ℝ :=
  b * c ^ (-(q - 1) / p) * KernelMoment.integral p j (2 * p - q)

/-- The power-normalized order-`j` variance coefficient is the kernel integral
at numerator exponent `(j - 1) * p`, scaled by `c ^ (1 / p)`. -/
@[expose] def varianceConstant (c p : ℝ) (j : ℕ) : ℝ :=
  c ^ (1 / p) * KernelMoment.integral p j (((j : ℝ) - 1) * p)

/-- The order-two and order-three normalized bias coefficients are positive for
positive scales `b` and `c`, exponents `p, q > 1`, and `2 * p - q > -1`. -/
lemma biasConstant_pos {b c p q : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hp : 1 < p) (hq : 1 < q) (hs : -1 < 2 * p - q)
    (j : ℕ) (hj : j = 2 ∨ j = 3) : 0 < biasConstant b c p q j := by
  apply mul_pos (mul_pos hb (Real.rpow_pos_of_pos hc _))
  apply KernelMoment.integral_pos
  · linarith only [hs]
  · rcases hj with rfl | rfl <;> norm_num <;> linarith

/-- The order-two and order-three normalized variance coefficients are positive
for spectral scale `c > 0` and exponent `p > 1`. -/
lemma varianceConstant_pos {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (j : ℕ) (hj : j = 2 ∨ j = 3) : 0 < varianceConstant c p j := by
  apply mul_pos (Real.rpow_pos_of_pos hc _)
  apply KernelMoment.integral_pos
  · rcases hj with rfl | rfl <;> norm_num <;> linarith
  · nlinarith

/-- For spectral scale `c > 0`, the ratio of the cubic variance coefficient to
the cubic bias coefficient is the ratio of their kernel moments scaled by `c ^ (q / p) / b`. -/
lemma varianceConstant_div_biasConstant {b c p q : ℝ} (hc : 0 < c) :
    varianceConstant c p 3 / biasConstant b c p q 3 =
      c ^ (q / p) * KernelMoment.integral p 3 (2 * p) /
        (b * KernelMoment.integral p 3 (2 * p - q)) := by
  have hpw : c ^ (1 / p) / c ^ (-(q - 1) / p) = c ^ (q / p) := by
    rw [← Real.rpow_sub hc]
    congr 1
    ring
  simp only [varianceConstant, biasConstant, Nat.cast_ofNat]
  norm_num only
  calc
    _ = (c ^ (1 / p) / c ^ (-(q - 1) / p)) *
        KernelMoment.integral p 3 (2 * p) /
          (b * KernelMoment.integral p 3 (2 * p - q)) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
    _ = _ := by rw [hpw]

private lemma variance_scale {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (j : ℕ) :
    c / c ^ j * c ^ ((((j : ℝ) - 1) * p + 1) / p) = c ^ (1 / p) := by
  have heq : c / c ^ j = c ^ (1 - (j : ℝ)) := by
    rw [Real.rpow_sub hc, Real.rpow_one, Real.rpow_natCast]
  rw [heq, ← Real.rpow_add hc]
  congr 1
  field_simp
  ring

private lemma bias_scale {b c p q : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (b / c ^ 2) * c ^ ((2 * p - q + 1) / p) = b * c ^ (-(q - 1) / p) := by
  have heq : (c ^ 2)⁻¹ = c ^ (-2 : ℝ) := by rw [Real.rpow_neg hc.le, Real.rpow_two]
  rw [div_eq_mul_inv, mul_assoc, heq, ← Real.rpow_add hc]
  congr 2
  field_simp
  ring

/-- For `c > 0`, `p > 1`, `q > 1`, order `j = 2` or `j = 3`, and
`2 * p - q > -1`, the bias factor multiplied by `(α n) ^ ((2 * p - q + 1) / p)`
tends to the bias constant as the eventually positive sequence `α` tends to zero. -/
lemma bias_normalized_tendsto {α : ℕ → ℝ} {b c p q : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hj : j = 2 ∨ j = 3)
    (hs : -1 < 2 * p - q)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n) ^ ((2 * p - q + 1) / p) * biasFactor b c p q j (α n))
      atTop (𝓝 (biasConstant b c p q j)) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < (j : ℝ) * p - (2 * p - q) - 1 := by
    rcases hj with rfl | rfl <;> norm_num <;> linarith
  have ht := (KernelMoment.normalized_series_tendsto hc hp0 hs hd hα hαpos).const_mul (b / c ^ 2)
  rw [← mul_assoc, bias_scale hc hp0] at ht
  simpa only [biasFactor, biasConstant, mul_left_comm (b / c ^ 2)] using ht

/-- For `c > 0`, `p > 1`, and order `j = 2` or `j = 3`, the variance moment
of the power-law spectrum multiplied by `(α n) ^ (((j - 1) * p + 1) / p)`
tends to the variance constant as the eventually positive sequence `α` tends to zero. -/
lemma variance_normalized_tendsto {α : ℕ → ℝ} {c p : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 1 < p) (hj : j = 2 ∨ j = 3)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ (α n) ^ ((((j : ℝ) - 1) * p + 1) / p) *
      SeriesRisk.varianceMoment (powerSequence c p) j (α n)) atTop
      (𝓝 (varianceConstant c p j)) := by
  have hp0 : 0 < p := by linarith
  have hs : -1 < ((j : ℝ) - 1) * p := by
    rcases hj with rfl | rfl <;> norm_num <;> linarith
  have hd : 0 < (j : ℝ) * p - (((j : ℝ) - 1) * p) - 1 := by nlinarith
  have ht := (KernelMoment.normalized_series_tendsto hc hp0 hs hd hα hαpos).const_mul (c / c ^ j)
  rw [← mul_assoc, variance_scale hc hp0] at ht
  simpa only [varianceMoment_eq hc j hj, varianceConstant, mul_left_comm (c / c ^ j)] using ht

/-- When `2 * p - q = -1` and `c`, `p`, and `j * p` are positive, dividing
the bias factor by `-log (α n)` gives the limit `b / (c ^ 2 * p)` as the
eventually positive sequence `α` tends to zero. -/
lemma bias_critical_tendsto {α : ℕ → ℝ} {b c p q : ℝ} {j : ℕ}
    (hc : 0 < c) (hp : 0 < p) (hj : 0 < (j : ℝ) * p) (hs : 2 * p - q = -1)
    (hα : Tendsto α atTop (𝓝 0)) (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ biasFactor b c p q j (α n) / (-Real.log (α n)))
      atTop (𝓝 (b / (c ^ 2 * p))) := by
  have ht := (KernelMoment.critical_series_tendsto hc hp hj hα hαpos).const_mul (b / c ^ 2)
  simpa only [biasFactor, hs, mul_div_assoc, div_mul_eq_div_div, mul_one, mul_one_div] using ht

/-- For `c > 0` and `2 * p - q < -1`, the bias factor tends to the squared
spectral source term as the eventually positive sequence `α` tends to zero. -/
lemma bias_saturated_tendsto {α : ℕ → ℝ} {b c p q : ℝ} {j : ℕ}
    (hc : 0 < c) (hs : 2 * p - q < -1) (hα : Tendsto α atTop (𝓝 0))
    (hαpos : ∀ᶠ n in atTop, 0 < α n) :
    Tendsto (fun n ↦ biasFactor b c p q j (α n)) atTop (𝓝 (scalarSourceNormSq b c p q)) := by
  have hρ : Tendsto (fun n ↦ α n / c) atTop (𝓝 0) := by simpa using hα.div_const c
  have hρpos : ∀ᶠ n in atTop, 0 ≤ α n / c :=
    hαpos.mono fun n hn ↦ (div_pos hn hc).le
  exact (KernelMoment.series_tendsto_at_zero hs hρ hρpos).const_mul (b / c ^ 2)

end TikhonovEstimation.PowerRisk
