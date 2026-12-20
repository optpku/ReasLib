/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Boundary limits of a quadratic perspective with a square-root term

Along the specified interior segments toward the nonnegative
horizontal axis, the function `y² / (2x) - 2√y` tends to zero.
Along a horizontal segment toward the positive vertical axis it
tends to positive infinity.

The horizontal-axis calculation uses a squeeze estimate for a
positive numerator tending to zero whose denominator is at least
as large. The vertical-axis calculation uses the reciprocal limit
at zero from above.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 26.
-/

public section

open Filter
open scoped Topology

namespace QuadraticOverLinear

/-- A nonnegative numerator tending to zero controls its square divided by a
denominator eventually at least as large. -/
theorem tendsto_sq_div_of_le {ι : Type*} {l : Filter ι} {s d : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < s i)
    (hle : ∀ᶠ i in l, s i ≤ d i) :
    Tendsto (fun i => (s i) ^ 2 / d i) l (𝓝 0) := by
  apply squeeze_zero' _ _ hs
  · filter_upwards [hpos, hle] with i hi hdi
    exact div_nonneg (sq_nonneg _) (hi.le.trans hdi)
  · filter_upwards [hpos, hle] with i hi hdi
    apply (div_le_iff₀ (hi.trans_le hdi)).2
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hdi hi.le

/-- The extended-real core tends to zero at each point on the nonnegative horizontal axis. -/
theorem tendsto_minusSqrt_on_horizontalAxis {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun t : ℝ => (((1 - t) ^ 2 / (2 * (a + (1 - t))) -
      2 * Real.sqrt (1 - t) : ℝ) : EReal)) (𝓝[<] 1) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) := by
    simpa [Pi.sub_def] using (continuousWithinAt_const.sub continuousWithinAt_id :
      ContinuousWithinAt (fun t : ℝ => 1 - t) (Set.Iio 1) 1).tendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < 1 - t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht
  have hquot := tendsto_sq_div_of_le hs hpos
    (d := fun t => 2 * (a + (1 - t))) (hpos.mono fun _ ht => by linarith)
  have hroot : Tendsto (fun t : ℝ => Real.sqrt (1 - t)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have hreal := hquot.sub (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hroot)
  have hreal' : Tendsto (fun t : ℝ => (1 - t) ^ 2 / (2 * (a + (1 - t))) -
      2 * Real.sqrt (1 - t)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using hreal
  have hcoe : Continuous (fun r : ℝ => (r : EReal)) :=
    (EReal.continuous_coe_iff (f := fun r : ℝ => r)).2 continuous_id
  simpa only [Function.comp_def, EReal.coe_zero] using
    (hcoe.continuousAt (x := 0)).tendsto.comp hreal'

/-- At a strictly positive vertical-axis ordinate, the same core diverges to infinity. -/
theorem tendsto_minusSqrt_on_verticalAxis {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => ((b ^ 2 / (2 * (1 - t)) - 2 * Real.sqrt b : ℝ) : EReal))
      (𝓝[<] 1) (𝓝 ⊤) := by
  apply EReal.tendsto_coe_nhds_top_iff.2
  have hs : Tendsto (fun t : ℝ => 2 * (1 - t)) (𝓝[<] 1) (𝓝 0) := by
    simpa [Pi.mul_def, Pi.sub_def] using (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id) :
      ContinuousWithinAt (fun t : ℝ => 2 * (1 - t)) (Set.Iio 1) 1).tendsto
  have hden : Tendsto (fun t : ℝ => 2 * (1 - t)) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hs, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < 2 * (1 - t)
    exact mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr ht)
  have hlarge := (tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop (sq_pos_of_pos hb)
  simpa [div_eq_mul_inv, Function.comp_def, sub_eq_add_neg] using
    (hlarge.atTop_add (tendsto_const_nhds (x := -(2 * Real.sqrt b))))
end QuadraticOverLinear
