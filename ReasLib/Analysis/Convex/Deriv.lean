/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw, Xuran Sun
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Darboux

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith

/-!
# Derivatives of real convex functions

At an interior point of the domain, the slopes of supporting affine lines
fill the interval between the left and right derivatives. The one-sided
derivative maps have the corresponding one-sided continuity, and equality
of the two derivatives characterizes differentiability at the point.

A differentiable convex function on an open domain has a continuous
derivative. For a twice continuously differentiable function on an open
interval, convexity is equivalent to nonnegativity of the second derivative.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 4, 24, and 25.
-/

public section

open Set Filter
open scoped Topology

namespace ConvexOn

variable {I : Set ℝ} {φ : ℝ → ℝ} {t x : ℝ}

/-- The derivative of a differentiable real convex function is continuous on its open domain. -/
theorem continuousOn_deriv_of_isOpen (hφ : ConvexOn ℝ I φ) (hI : IsOpen I)
    (hd : DifferentiableOn ℝ φ I) : ContinuousOn (deriv φ) I := by
  have hd' : ∀ z ∈ I, DifferentiableAt ℝ φ z :=
    fun z hz => (hd z hz).differentiableAt (hI.mem_nhds hz)
  have hm := hφ.monotoneOn_deriv hd'
  have hi := hφ.1.ordConnected.image_deriv hd'
  intro x hx
  apply tendsto_order.2
  constructor
  · intro b hb
    by_cases hall : ∀ y ∈ I, b < deriv φ y
    · exact Filter.eventually_of_mem self_mem_nhdsWithin hall
    push Not at hall
    obtain ⟨z, hz, hzb⟩ := hall
    obtain ⟨m, hbm, hmx⟩ := exists_between hb
    obtain ⟨y, hy, hym⟩ := hi.out ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩ (show m ∈ Icc _ _ from ⟨hzb.trans hbm.le, hmx.le⟩)
    have hyx : y < x := lt_of_not_ge fun h => hmx.not_ge (hym ▸ hm hx hy h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hyx)] with w hw hyw
    exact hbm.trans_le (hym ▸ hm hy hw hyw.le)
  · intro b hb
    by_cases hall : ∀ y ∈ I, deriv φ y < b
    · exact Filter.eventually_of_mem self_mem_nhdsWithin hall
    push Not at hall
    obtain ⟨z, hz, hbz⟩ := hall
    obtain ⟨m, hxm, hmb⟩ := exists_between hb
    obtain ⟨y, hy, hym⟩ := hi.out ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩ (show m ∈ Icc _ _ from ⟨hxm.le, hmb.le.trans hbz⟩)
    have hxy : x < y := lt_of_not_ge fun h => hxm.not_ge (hym ▸ hm hy hx h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxy)] with w hw hwy
    exact lt_of_le_of_lt (hym ▸ hm hw hy hwy.le) hmb

/-- A real number `t` is a supporting slope of a
convex function at an interior point `x` exactly when it lies between the left and right
derivatives at `x`. -/
-- Proof sketch: For `y > x`, compare `t` with secant slopes using the right derivative; for
-- `y < x`, compare with secant slopes using the left derivative, then combine the two directions.
theorem supportingSlope_iff (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) :
    (∀ y ∈ I, φ x + t * (y - x) ≤ φ y) ↔
      t ∈ Icc (derivWithin φ (Iio x) x) (derivWithin φ (Ioi x) x) := by
  constructor
  · intro ht
    constructor
    · -- For secants ending to the left of `x`, the supporting-line inequality bounds the slope
      -- from above, so the left derivative, as a supremum of such slopes, is at most `t`.
      rw [hφ.leftDeriv_eq_sSup_slope_of_mem_interior hx]
      refine csSup_le ?_ ?_
      · rw [image_nonempty]
        rcases mem_interior_iff_mem_nhds.mp hx with hx'
        rw [mem_nhds_iff_exists_Ioo_subset] at hx'
        obtain ⟨u, v, huv, huvI⟩ := hx'
        obtain ⟨z, huz, hzx⟩ := exists_between huv.1
        exact ⟨z, huvI ⟨huz, hzx.trans huv.2⟩, hzx⟩
      · rintro _ ⟨z, ⟨hzI, hzx : z < x⟩, rfl⟩
        have htz := ht z hzI
        rw [slope_def_field]
        exact (div_le_iff_of_neg (sub_neg.mpr hzx)).2 (by linarith)
    · -- For secants starting to the right of `x`, the same inequality bounds the slope from
      -- below, so `t` is at most the right derivative, the infimum of those slopes.
      rw [hφ.rightDeriv_eq_sInf_slope_of_mem_interior hx]
      refine le_csInf ?_ ?_
      · rw [image_nonempty]
        rcases mem_interior_iff_mem_nhds.mp hx with hx'
        rw [mem_nhds_iff_exists_Ioo_subset] at hx'
        obtain ⟨u, v, huv, huvI⟩ := hx'
        obtain ⟨z, hxz, hzv⟩ := exists_between huv.2
        exact ⟨z, huvI ⟨huv.1.trans hxz, hzv⟩, hxz⟩
      · rintro _ ⟨z, ⟨hzI, hxz : x < z⟩, rfl⟩
        have htz := ht z hzI
        rw [slope_def_field]
        exact (le_div_iff₀ (sub_pos.mpr hxz)).2 (by linarith)
  · rintro ⟨htLeft, htRight⟩ y hyI
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · -- On the left of `x`, the secant slope is bounded by the left derivative, hence by `t`.
      have hslope : slope φ x y ≤ t := by
        calc
          slope φ x y = slope φ y x := by rw [slope_comm]
          _ ≤ derivWithin φ (Iio x) x := by
            exact hφ.slope_le_leftDeriv_of_mem_interior hyI hx hyx
          _ ≤ t := htLeft
      rw [slope_def_field] at hslope
      have hyx' : y - x < 0 := sub_neg.mpr hyx
      exact by
        have : t * (y - x) ≤ φ y - φ x := (div_le_iff_of_neg hyx').1 hslope
        linarith
    · -- At `y = x` the supporting-line inequality is tautological.
      simp
    · -- On the right of `x`, `t` is bounded by the right derivative, hence by the secant slope.
      have hslope : t ≤ slope φ x y := by
        calc
          t ≤ derivWithin φ (Ioi x) x := htRight
          _ ≤ slope φ x y := by
            exact hφ.rightDeriv_le_slope_of_mem_interior hx hyI hxy
      rw [slope_def_field] at hslope
      have hxy' : 0 < y - x := sub_pos.mpr hxy
      exact by
        have : t * (y - x) ≤ φ y - φ x := (le_div_iff₀ hxy').1 hslope
        linarith

/-- the right derivative at a smaller interior point is bounded by the
left derivative at a larger interior point. -/
lemma rightDeriv_le_leftDeriv_of_lt
    (hφ : ConvexOn ℝ I φ) {u v : ℝ} (hu : u ∈ interior I) (hv : v ∈ interior I)
    (huv : u < v) :
    derivWithin φ (Ioi u) u ≤ derivWithin φ (Iio v) v := by
  -- Compare both one-sided derivatives to the secant slope joining `u` and `v`.
  calc
    derivWithin φ (Ioi u) u ≤ slope φ u v := by
      exact hφ.rightDeriv_le_slope_of_mem_interior hu (interior_subset hv) huv
    _ ≤ derivWithin φ (Iio v) v := by
      exact hφ.slope_le_leftDeriv_of_mem_interior (interior_subset hu) hv huv

/-- any strict lower bound on `D⁻φ(x)` is eventually a lower bound on the
nearby left derivatives from the left. -/
private lemma eventually_lt_leftDeriv_of_lt
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) {r : ℝ}
    (hr : r < derivWithin φ (Iio x) x) :
    ∀ᶠ z in 𝓝[<] x, r < derivWithin φ (Iio z) z := by
  have hnonempty : (slope φ x '' {y | y ∈ I ∧ y < x}).Nonempty := by
    rcases mem_interior_iff_mem_nhds.mp hx with hx'
    rw [mem_nhds_iff_exists_Ioo_subset] at hx'
    obtain ⟨u, v, huv, huvI⟩ := hx'
    obtain ⟨z, huz, hzx⟩ := exists_between huv.1
    exact ⟨slope φ x z, ⟨z, ⟨huvI ⟨huz, hzx.trans huv.2⟩, hzx⟩, rfl⟩⟩
  rw [hφ.leftDeriv_eq_sSup_slope_of_mem_interior hx] at hr
  obtain ⟨m, hm, hry⟩ := exists_lt_of_lt_csSup hnonempty hr
  rcases hm with ⟨y, ⟨hyI, hyx⟩, rfl⟩
  have hcontφ : ContinuousAt φ x := by
    exact hφ.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hcontSlope : ContinuousAt (fun z : ℝ ↦ slope φ y z) x := by
    -- The fixed-left-endpoint secant slope is continuous away from `y`.
    rw [show (fun z : ℝ ↦ slope φ y z) = fun z ↦ (φ z - φ y) / (z - y) by
      ext z
      rw [slope_def_field]]
    refine (hcontφ.sub continuousAt_const).div ?_ ?_
    · exact continuousAt_id.sub continuousAt_const
    · exact sub_ne_zero.mpr hyx.ne'
  have hSlopeEvent : ∀ᶠ z in 𝓝[<] x, r < slope φ y z := by
    have : ∀ᶠ z in 𝓝 x, r < slope φ y z := by
      have hry' : r < slope φ y x := by simpa [slope_comm] using hry
      exact hcontSlope.eventually (Ioi_mem_nhds hry')
    exact this.filter_mono nhdsWithin_le_nhds
  have hInteriorEvent : ∀ᶠ z in 𝓝[<] x, z ∈ interior I := by
    exact (nhdsWithin_le_nhds : 𝓝[<] x ≤ 𝓝 x) (isOpen_interior.mem_nhds hx)
  have hRightOfY : ∀ᶠ z in 𝓝[<] x, y < z := by
    exact (nhdsWithin_le_nhds : 𝓝[<] x ≤ 𝓝 x) (Ioi_mem_nhds hyx)
  -- Near `x`, the fixed secant slope sits below the nearby left derivatives.
  filter_upwards [hSlopeEvent, hInteriorEvent, hRightOfY] with z hzSlope hzInterior hyz
  exact hzSlope.trans_le (hφ.slope_le_leftDeriv_of_mem_interior hyI hzInterior hyz)

/-- any strict upper bound on `D⁺φ(x)` is eventually an upper bound on the
nearby right derivatives from the right. -/
private lemma eventually_rightDeriv_lt_of_gt
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) {r : ℝ}
    (hr : derivWithin φ (Ioi x) x < r) :
    ∀ᶠ z in 𝓝[>] x, derivWithin φ (Ioi z) z < r := by
  have hnonempty : (slope φ x '' {y | y ∈ I ∧ x < y}).Nonempty := by
    rcases mem_interior_iff_mem_nhds.mp hx with hx'
    rw [mem_nhds_iff_exists_Ioo_subset] at hx'
    obtain ⟨u, v, huv, huvI⟩ := hx'
    obtain ⟨z, hxz, hzv⟩ := exists_between huv.2
    exact ⟨slope φ x z, ⟨z, ⟨huvI ⟨huv.1.trans hxz, hzv⟩, hxz⟩, rfl⟩⟩
  rw [hφ.rightDeriv_eq_sInf_slope_of_mem_interior hx] at hr
  obtain ⟨m, hm, hyr⟩ := exists_lt_of_csInf_lt hnonempty hr
  rcases hm with ⟨y, ⟨hyI, hxy⟩, rfl⟩
  have hcontφ : ContinuousAt φ x := by
    exact hφ.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hcontSlope : ContinuousAt (fun z : ℝ ↦ slope φ z y) x := by
    -- The fixed-right-endpoint secant slope is continuous away from `y`.
    rw [show (fun z : ℝ ↦ slope φ z y) = fun z ↦ (φ y - φ z) / (y - z) by
      ext z
      rw [slope_def_field]]
    refine (continuousAt_const.sub hcontφ).div ?_ ?_
    · exact continuousAt_const.sub continuousAt_id
    · exact sub_ne_zero.mpr hxy.ne'
  have hSlopeEvent : ∀ᶠ z in 𝓝[>] x, slope φ z y < r := by
    have : ∀ᶠ z in 𝓝 x, slope φ z y < r := by
      exact hcontSlope.eventually (Iio_mem_nhds hyr)
    exact this.filter_mono nhdsWithin_le_nhds
  have hInteriorEvent : ∀ᶠ z in 𝓝[>] x, z ∈ interior I := by
    change interior I ∈ 𝓝[>] x
    exact (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x) (isOpen_interior.mem_nhds hx)
  have hLeftOfY : ∀ᶠ z in 𝓝[>] x, z < y := by
    exact (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x) (Iio_mem_nhds hxy)
  -- Near `x`, the nearby right derivatives sit below the fixed secant slope.
  filter_upwards [hSlopeEvent, hInteriorEvent, hLeftOfY] with z hzSlope hzInterior hzy
  exact (hφ.rightDeriv_le_slope_of_mem_interior hzInterior hyI hzy).trans_lt hzSlope

/-- The left-derivative map of a convex function is left continuous on the interior of the
interval. -/
-- From the left, secant slopes propagate strict lower bounds and monotonicity gives strict
-- upper bounds.
theorem continuousWithinAt_leftDeriv
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) :
    ContinuousWithinAt (fun z ↦ derivWithin φ (Iio z) z) (Iic x) x := by
  rw [← continuousWithinAt_Iio_iff_Iic]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    -- Strict lower bounds propagate from the left via the secant-slope characterization.
    exact eventually_lt_leftDeriv_of_lt hφ hx hr
  · intro r hr
    -- Strict upper bounds come from monotonicity of the left-derivative map.
    have hInteriorEvent : ∀ᶠ z in 𝓝[<] x, z ∈ interior I := by
      exact (nhdsWithin_le_nhds : 𝓝[<] x ≤ 𝓝 x) (isOpen_interior.mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, hInteriorEvent] with z hzx hzInterior
    exact (hφ.monotoneOn_leftDeriv hzInterior hx hzx.le).trans_lt hr

/-- The right-derivative map of a convex function is right continuous on the interior of the
interval. -/
-- From the right, monotonicity gives strict lower bounds and secant slopes propagate strict
-- upper bounds.
theorem continuousWithinAt_rightDeriv
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) :
    ContinuousWithinAt (fun z ↦ derivWithin φ (Ioi z) z) (Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    -- Strict lower bounds come from monotonicity of the right-derivative map.
    have hInteriorEvent : ∀ᶠ z in 𝓝[>] x, z ∈ interior I := by
      exact (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x) (isOpen_interior.mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, hInteriorEvent] with z hxz hzInterior
    exact hr.trans_le (hφ.monotoneOn_rightDeriv hx hzInterior hxz.le)
  · intro r hr
    -- Strict upper bounds propagate from the right via the secant-slope characterization.
    exact eventually_rightDeriv_lt_of_gt hφ hx hr

/-- At any interior point where the left-derivative map
is continuous, the left and right derivatives of a convex function coincide. -/
-- The right derivative at `x` bounds the left derivatives to its right from below.
-- Pass to the limit by continuity at `x` and use the pointwise order of the derivatives.
theorem leftDeriv_eq_rightDeriv_of_continuousAt_leftDeriv
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I)
    (hcont : ContinuousAt (fun z ↦ derivWithin φ (Iio z) z) x) :
    derivWithin φ (Iio x) x = derivWithin φ (Ioi x) x := by
  refine le_antisymm (hφ.leftDeriv_le_rightDeriv_of_mem_interior hx) ?_
  by_contra hlt
  let r := (derivWithin φ (Iio x) x + derivWithin φ (Ioi x) x) / 2
  have hrLeft : derivWithin φ (Iio x) x < r := by
    dsimp [r]
    linarith
  have hrRight : r < derivWithin φ (Ioi x) x := by
    dsimp [r]
    linarith
  have hcontRight : ContinuousWithinAt (fun z ↦ derivWithin φ (Iio z) z) (Ioi x) x := by
    exact (continuousWithinAt_Ioi_iff_Ici).2 hcont.continuousWithinAt
  have hEventuallyLt : ∀ᶠ z in 𝓝[>] x, derivWithin φ (Iio z) z < r := by
    exact hcontRight.eventually (Iio_mem_nhds hrLeft)
  have hInteriorEvent : ∀ᶠ z in 𝓝[>] x, z ∈ interior I := by
    rcases mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hx) with
      ⟨u, v, huv, huvI⟩
    filter_upwards [Ioo_mem_nhdsGT huv.2] with z hz
    exact huvI ⟨huv.1.trans hz.1, hz.2⟩
  have hRightEvent : ∀ᶠ z in 𝓝[>] x, x < z := by
    exact self_mem_nhdsWithin
  have hEventually :
      ∀ᶠ z in 𝓝[>] x, x < z ∧ derivWithin φ (Iio z) z < r ∧ z ∈ interior I :=
    hRightEvent.and (hEventuallyLt.and hInteriorEvent)
  have hFalse : ∀ᶠ z in 𝓝[>] x, False := by
    filter_upwards [hEventually] with z hz
    exact (not_le_of_gt hrRight)
      ((rightDeriv_le_leftDeriv_of_lt hφ hx hz.2.2 hz.1).trans hz.2.1.le)
  have : ¬ (𝓝[>] x).NeBot := by
    rw [Filter.eventually_false_iff_eq_bot.mp hFalse]
    simp
  exact this inferInstance

/-- At any interior point where the right-derivative
map is continuous, the left and right derivatives of a convex function coincide. -/
-- The left derivative at `x` bounds the right derivatives to its left from above.
-- Pass to the limit by continuity at `x` and use the pointwise order of the derivatives.
theorem leftDeriv_eq_rightDeriv_of_continuousAt_rightDeriv
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I)
    (hcont : ContinuousAt (fun z ↦ derivWithin φ (Ioi z) z) x) :
    derivWithin φ (Iio x) x = derivWithin φ (Ioi x) x := by
  refine le_antisymm (hφ.leftDeriv_le_rightDeriv_of_mem_interior hx) ?_
  by_contra hlt
  let r := (derivWithin φ (Iio x) x + derivWithin φ (Ioi x) x) / 2
  have hrLeft : derivWithin φ (Iio x) x < r := by
    dsimp [r]
    linarith
  have hrRight : r < derivWithin φ (Ioi x) x := by
    dsimp [r]
    linarith
  have hcontLeft : ContinuousWithinAt (fun z ↦ derivWithin φ (Ioi z) z) (Iio x) x := by
    exact (continuousWithinAt_Iio_iff_Iic).2 hcont.continuousWithinAt
  have hEventuallyGt : ∀ᶠ z in 𝓝[<] x, r < derivWithin φ (Ioi z) z := by
    exact hcontLeft.eventually (Ioi_mem_nhds hrRight)
  have hInteriorEvent : ∀ᶠ z in 𝓝[<] x, z ∈ interior I := by
    rcases mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hx) with
      ⟨u, v, huv, huvI⟩
    filter_upwards [Ioo_mem_nhdsLT huv.1] with z hz
    exact huvI ⟨hz.1, hz.2.trans huv.2⟩
  have hLeftEvent : ∀ᶠ z in 𝓝[<] x, z < x := by
    exact self_mem_nhdsWithin
  have hEventually :
      ∀ᶠ z in 𝓝[<] x, z < x ∧ r < derivWithin φ (Ioi z) z ∧ z ∈ interior I :=
    hLeftEvent.and (hEventuallyGt.and hInteriorEvent)
  have hFalse : ∀ᶠ z in 𝓝[<] x, False := by
    filter_upwards [hEventually] with z hz
    exact (not_le_of_gt hz.2.1)
      ((rightDeriv_le_leftDeriv_of_lt hφ hz.2.2 hx hz.1).trans hrLeft.le)
  have : ¬ (𝓝[<] x).NeBot := by
    rw [Filter.eventually_false_iff_eq_bot.mp hFalse]
    simp
  exact this inferInstance

/-- when the one-sided derivatives agree at an interior point, they give
the ordinary derivative. -/
private lemma hasDerivAt_of_leftDeriv_eq_rightDeriv
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I)
    (hEq : derivWithin φ (Iio x) x = derivWithin φ (Ioi x) x) :
    HasDerivAt φ (derivWithin φ (Ioi x) x) x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · -- The left secant slopes converge to `D⁻φ(x)`, which equals `D⁺φ(x)` by hypothesis.
    have hleft : Filter.Tendsto (slope φ x) (𝓝[<] x) (𝓝 (derivWithin φ (Iio x) x)) := by
      rw [← hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
      exact hφ.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    simpa [hEq] using hleft
  · -- The right secant slopes converge to `D⁺φ(x)` directly.
    rw [← hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    exact hφ.hasDerivWithinAt_rightDeriv_of_mem_interior hx

/-- A convex function is differentiable at an interior
point exactly when its left and right derivatives at that point agree. -/
-- Proof sketch: If `φ` is differentiable, both one-sided derivatives equal the ordinary
-- derivative; conversely, equality of the one-sided derivatives upgrades the two one-sided limits
-- of the secant slopes to a single derivative.
theorem differentiableAt_iff_leftDeriv_eq_rightDeriv
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) :
    DifferentiableAt ℝ φ x ↔
      derivWithin φ (Iio x) x = derivWithin φ (Ioi x) x := by
  constructor
  · intro hxdiff
    have hf' := hxdiff.hasDerivAt
    have hleft : Filter.Tendsto (slope φ x) (𝓝[<] x) (𝓝 (derivWithin φ (Iio x) x)) := by
      rw [← hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
      exact hφ.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have hright : Filter.Tendsto (slope φ x) (𝓝[>] x) (𝓝 (derivWithin φ (Ioi x) x)) := by
      rw [← hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
      exact hφ.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    have hleft' : Filter.Tendsto (slope φ x) (𝓝[<] x) (𝓝 (deriv φ x)) := by
      exact hf'.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)
    have hright' : Filter.Tendsto (slope φ x) (𝓝[>] x) (𝓝 (deriv φ x)) := by
      exact hf'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
    have hEqLeft : derivWithin φ (Iio x) x = deriv φ x := tendsto_nhds_unique hleft hleft'
    have hEqRight : derivWithin φ (Ioi x) x = deriv φ x := tendsto_nhds_unique hright hright'
    exact hEqLeft.trans hEqRight.symm
  · intro hEq
    exact (hasDerivAt_of_leftDeriv_eq_rightDeriv hφ hx hEq).differentiableAt

/-- At an interior differentiability point of a convex
function, the ordinary derivative agrees with the right derivative. -/
theorem deriv_eq_rightDeriv_of_differentiableAt
    (hφ : ConvexOn ℝ I φ) (hx : x ∈ interior I) (hxdiff : DifferentiableAt ℝ φ x) :
    deriv φ x = derivWithin φ (Ioi x) x := by
  -- Once the one-sided derivatives agree, the ordinary derivative is exactly that common value.
  have hEq :=
    (differentiableAt_iff_leftDeriv_eq_rightDeriv hφ hx).mp hxdiff
  exact (hasDerivAt_of_leftDeriv_eq_rightDeriv hφ hx hEq).deriv

end ConvexOn

/-- Nonnegative second derivative implies convexity on an open interval. -/
lemma convexOn_Ioo_of_second_deriv_nonneg {f : ℝ → ℝ} {α β : ℝ}
    (hcont : ContDiffOn ℝ 2 f (Set.Ioo α β))
    (hderiv2 : ∀ x ∈ Set.Ioo α β, 0 ≤ deriv (deriv f) x) :
    ConvexOn ℝ (Set.Ioo α β) f := by
  have hcont_deriv : ContinuousOn (deriv f) (Set.Ioo α β) :=
    hcont.continuousOn_deriv_of_isOpen (hs := isOpen_Ioo) (hn := by decide)
  have hdiff_deriv : DifferentiableOn ℝ (deriv f) (Set.Ioo α β) := by
    have hcont' : ContDiffOn ℝ 1 (deriv f) (Set.Ioo α β) :=
      hcont.deriv_of_isOpen (m := 1) (hs := isOpen_Ioo) (hmn := by decide)
    exact hcont'.differentiableOn_one
  have hmono : MonotoneOn (deriv f) (Set.Ioo α β) := by
    refine monotoneOn_of_deriv_nonneg (D := Set.Ioo α β) (hD := convex_Ioo α β)
      (f := deriv f) hcont_deriv ?_ ?_
    · simpa [interior_Ioo] using hdiff_deriv
    · simpa [interior_Ioo] using hderiv2
  have hcont_f : ContinuousOn f (Set.Ioo α β) := hcont.continuousOn
  have hdiff_f : DifferentiableOn ℝ f (Set.Ioo α β) :=
    hcont.differentiableOn (by decide)
  refine (MonotoneOn.convexOn_of_deriv (D := Set.Ioo α β) (hD := convex_Ioo α β)
    (f := f) hcont_f ?_ ?_)
  · simpa [interior_Ioo] using hdiff_f
  · simpa [interior_Ioo] using hmono

/-- Convexity on an open interval forces a nonnegative second derivative. -/
lemma second_deriv_nonneg_of_convexOn_Ioo {f : ℝ → ℝ} {α β : ℝ}
    (hcont : ContDiffOn ℝ 2 f (Set.Ioo α β)) (hconv : ConvexOn ℝ (Set.Ioo α β) f) :
    ∀ x ∈ Set.Ioo α β, 0 ≤ deriv (deriv f) x := by
  intro x hx
  have hdiff_f : DifferentiableOn ℝ f (Set.Ioo α β) :=
    hcont.differentiableOn (by decide)
  have hdiff_at : ∀ y ∈ Set.Ioo α β, DifferentiableAt ℝ f y := by
    intro y hy
    exact hdiff_f.differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hmono : MonotoneOn (deriv f) (Set.Ioo α β) :=
    hconv.monotoneOn_deriv hdiff_at
  have hnonneg : 0 ≤ derivWithin (deriv f) (Set.Ioo α β) x :=
    (MonotoneOn.derivWithin_nonneg (g := deriv f) (s := Set.Ioo α β) (x := x) hmono)
  simpa [derivWithin_of_isOpen (f := deriv f) isOpen_Ioo hx] using hnonneg

/-- Let `f` be a twice continuously differentiable real-valued function on an
open interval `(α, β)`. Then `f` is convex iff its second derivative `f''` is
nonnegative throughout `(α, β)`. -/
theorem convexOn_interval_iff_second_deriv_nonneg {f : ℝ → ℝ} {α β : ℝ}
    (hcont : ContDiffOn ℝ 2 f (Set.Ioo α β)) :
    ConvexOn ℝ (Set.Ioo α β) f ↔
      ∀ x ∈ Set.Ioo α β, 0 ≤ deriv (deriv f) x := by
  constructor
  · intro hconv
    exact second_deriv_nonneg_of_convexOn_Ioo (hcont := hcont) hconv
  · intro hderiv2
    exact convexOn_Ioo_of_second_deriv_nonneg (hcont := hcont) hderiv2
