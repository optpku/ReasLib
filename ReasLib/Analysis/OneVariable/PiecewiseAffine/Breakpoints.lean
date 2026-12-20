/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LocalConvexity
public import ReasLib.Analysis.OneVariable.PiecewiseAffine
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intrinsic breakpoints of piecewise-affine functions

The intrinsic breakpoints on `[0, 1]` are the endpoints and those interior
points that occur as breakpoints in every piecewise-affine representation.
An interior point outside this set has an affine neighbourhood and is locally
convex. For a period-one function, the left and right affine slopes at a point
agree with the corresponding slopes at its fractional part. Unequal side slopes
on `[0, 1)` force an intrinsic breakpoint.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 6, Section 6.5.
-/

@[expose] public section

namespace PiecewiseLinearOnInterval

variable {π : ℝ → ℝ}

/-- The checkpoints of a piecewise-affine witness on `[0, 1]` are its breakpoints together with
the endpoints `0` and `1`. -/
noncomputable def breakpointCheckpoints {π : ℝ → ℝ}
    (hpiece : PiecewiseLinearOnInterval 0 1 π) : Finset ℝ :=
  insert 0 (insert 1 hpiece.breakpoints)

/-- An intrinsic unit-interval breakpoint is either `0` or `1`, or a point of `[0, 1]` that
belongs to the breakpoint finset of every piecewise-affine witness there. -/
def IsUnitBreakpoint (π : ℝ → ℝ) (x : ℝ) : Prop :=
  x = 0 ∨ x = 1 ∨
    (x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ hpiece : PiecewiseLinearOnInterval 0 1 π, x ∈ hpiece.breakpoints)

/-- An interior point outside the intrinsic breakpoint set lies in an open interval on which the
function agrees with a single affine formula from a piecewise-affine witness. -/
lemma hasAffineOpenInterval_of_not_isUnitBreakpoint
    (_hpiece : PiecewiseLinearOnInterval 0 1 π) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnot : ¬ IsUnitBreakpoint π x) :
    ∃ a b m c : ℝ, a < x ∧ x < b ∧ Set.EqOn π (fun y ↦ m * y + c) (Set.Ioo a b) := by
  classical
  -- Since `x` is outside the intrinsic breakpoint set, some witness omits it from the raw breakpoint set.
  have hx_unit : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hnot_all :
      ¬ ∀ hpiece' : PiecewiseLinearOnInterval 0 1 π, x ∈ hpiece'.breakpoints := by
    intro hall
    exact hnot (Or.inr <| Or.inr ⟨hx_unit, hall⟩)
  have hnot_all' :
      ∃ hpiece' : PiecewiseLinearOnInterval 0 1 π, x ∉ hpiece'.breakpoints := by
    simpa [not_forall] using hnot_all
  rcases hnot_all' with ⟨hpiece', hx_not_break⟩
  have hcover := hpiece'.cover hx_unit
  rw [Set.mem_iUnion] at hcover
  rcases hcover with ⟨j, hx_piece⟩
  have hlower_lt : hpiece'.lower j < x := by
    -- If `x` were the left endpoint of the owning piece, that endpoint would be a raw breakpoint.
    by_contra hlower
    have hxeq : x = hpiece'.lower j := le_antisymm (not_lt.mp hlower) hx_piece.1
    have hx_mem_break : x ∈ hpiece'.breakpoints := by
      subst hxeq
      refine Finset.mem_filter.mpr ?_
      refine ⟨?_, hx_unit⟩
      exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_image.mpr ⟨j, by simp, rfl⟩
    exact hx_not_break hx_mem_break
  have hx_lt_upper : x < hpiece'.upper j := by
    -- The same endpoint argument rules out `x` as the right endpoint of the owning piece.
    by_contra hupper
    have hxeq : x = hpiece'.upper j := le_antisymm hx_piece.2 (not_lt.mp hupper)
    have hx_mem_break : x ∈ hpiece'.breakpoints := by
      subst hxeq
      refine Finset.mem_filter.mpr ?_
      refine ⟨?_, hx_unit⟩
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨j, by simp, rfl⟩
    exact hx_not_break hx_mem_break
  refine ⟨hpiece'.lower j, hpiece'.upper j, hpiece'.slope j, hpiece'.intercept j,
    hlower_lt, hx_lt_upper, ?_⟩
  -- On the open cell, the witness affine formula is available by restricting the owning piece.
  intro y hy
  exact hpiece'.eq_affine j y ⟨le_of_lt hy.1, le_of_lt hy.2⟩

/-- An interior point outside the intrinsic breakpoint set has a convex neighborhood on which
the function agrees with an affine formula from a piecewise-affine witness. -/
lemma hasAffineNeighborhood_of_not_isUnitBreakpoint
    (_hpiece : PiecewiseLinearOnInterval 0 1 π) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnot : ¬ IsUnitBreakpoint π x) :
    ∃ s : Set ℝ, s ∈ nhds x ∧ Convex ℝ s ∧ ∃ m b : ℝ, Set.EqOn π (fun y ↦ m * y + b) s := by
  -- Repackage the explicit affine interval into the neighborhood-based local form used later.
  rcases hasAffineOpenInterval_of_not_isUnitBreakpoint (π := π) _hpiece hx hnot with
    ⟨a, b, m, c, ha, hb, hEq⟩
  refine ⟨Set.Ioo a b, ?_, convex_Ioo _ _, m, c, hEq⟩
  · -- The strict inequalities place the open cell inside the neighborhood filter of `x`.
    exact isOpen_Ioo.mem_nhds ⟨ha, hb⟩

/-- Any interior point that is not an intrinsic unit-interval breakpoint is locally convex. -/
lemma locallyConvexAt_of_not_isUnitBreakpoint
    (hpiece : PiecewiseLinearOnInterval 0 1 π) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnot : ¬ IsUnitBreakpoint π x) :
    LocallyConvexAt π x := by
  -- Apply the local convexity criterion to the affine-neighborhood witness.
  rcases hasAffineNeighborhood_of_not_isUnitBreakpoint (π := π) hpiece hx hnot with
    ⟨s, hs_nhds, hs_convex, m, b, hEq⟩
  exact locallyConvexAt_of_affineNeighborhood hs_nhds hs_convex hEq

/-- Every intrinsic unit-interval breakpoint lies in the endpoint-augmented checkpoint finset of
any piecewise-affine witness on the interval. -/
theorem IsUnitBreakpoint.mem_breakpointCheckpoints
    {hpiece : PiecewiseLinearOnInterval 0 1 π} {x : ℝ}
    (hx : IsUnitBreakpoint π x) :
    x ∈ breakpointCheckpoints hpiece := by
  -- Unpack the intrinsic breakpoint cases and reinsert the point into the chosen witness.
  rcases hx with rfl | rfl | ⟨_hx_unit, hx_breaks⟩
  · simp [breakpointCheckpoints]
  · simp [breakpointCheckpoints]
  · simp [breakpointCheckpoints, hx_breaks hpiece]

/-- Every intrinsic unit-interval breakpoint lies in the closed unit interval. -/
theorem IsUnitBreakpoint.mem_unitInterval {x : ℝ}
    (hx : IsUnitBreakpoint π x) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  -- The intrinsic breakpoint definition only adds the endpoints `0` and `1` to the unit interval.
  rcases hx with rfl | rfl | hx_unit
  · simp
  · simp
  · exact hx_unit.1

/-- Around any fixed point, the finite raw breakpoint set contains no other point in a
sufficiently small ball. -/
private lemma existsBreakpointFreeRadius
    (hpiece : PiecewiseLinearOnInterval 0 1 π) (x : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ z ∈ hpiece.breakpoints, |z - x| < ε → z = x := by
  classical
  let s : Finset ℝ := hpiece.breakpoints.erase x
  have hx_compl : x ∈ (↑s : Set ℝ)ᶜ := by
    simp [s]
  have hcompl_nhds : (↑s : Set ℝ)ᶜ ∈ nhds x :=
    s.isClosed.isOpen_compl.mem_nhds hx_compl
  rcases Metric.mem_nhds_iff.mp hcompl_nhds with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, ?_⟩
  intro z hz hz_near
  by_contra hzx
  have hz_s : z ∈ s := by
    simp [s, hz, hzx]
  have hz_ball : z ∈ Metric.ball x ε := by
    simpa [Real.dist_eq, abs_sub_comm] using hz_near
  exact (hball hz_ball) hz_s

/-- A piecewise-linear witness provides one anchored affine formula immediately to the right of
every point of `[0,1)`. -/
private lemma piecewiseLinearHasAffineRightAt
    (hpiece : PiecewiseLinearOnInterval 0 1 π) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ v m : ℝ, x < v ∧
      Set.EqOn π (fun y ↦ π x + m * (y - x)) (Set.Icc x v) := by
  classical
  rcases existsBreakpointFreeRadius hpiece x with ⟨ε, hε, hfree⟩
  let d : ℝ := min (ε / 2) ((1 - x) / 2)
  let v : ℝ := x + d
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (half_pos hε) (half_pos (sub_pos.mpr hx.2))
  have hdε : d < ε := by
    dsimp [d]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hv_unit : v ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [v]
      linarith [hx.1]
    · dsimp [v, d]
      have hd_bound : d ≤ (1 - x) / 2 := min_le_right _ _
      linarith
  have hv_cover := hpiece.cover hv_unit
  rw [Set.mem_iUnion] at hv_cover
  rcases hv_cover with ⟨j, hv_piece⟩
  have hlower_le_x : hpiece.lower j ≤ x := by
    by_contra hnot
    have hx_lower : x < hpiece.lower j := lt_of_not_ge hnot
    have hlower_unit : hpiece.lower j ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact hx.1.trans hx_lower.le
      · exact (hv_piece.1.trans hv_unit.2)
    have hlower_break : hpiece.lower j ∈ hpiece.breakpoints := by
      refine Finset.mem_filter.mpr ⟨?_, hlower_unit⟩
      have hj_univ : j ∈ Finset.univ := Finset.mem_univ j
      exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_image.mpr ⟨j, hj_univ, rfl⟩
    have hlower_near : |hpiece.lower j - x| < ε := by
      rw [abs_of_pos (sub_pos.mpr hx_lower)]
      dsimp [v] at hv_piece
      linarith [hv_piece.1, hdε]
    have hlower_eq := hfree (hpiece.lower j) hlower_break hlower_near
    exact (ne_of_gt hx_lower) hlower_eq
  have hx_lt_v : x < v := by simpa [v] using hd
  have hx_piece : x ∈ Set.Icc (hpiece.lower j) (hpiece.upper j) :=
    ⟨hlower_le_x, le_trans hx_lt_v.le hv_piece.2⟩
  refine ⟨v, hpiece.slope j, hx_lt_v, ?_⟩
  intro y hy
  have hy_piece : y ∈ Set.Icc (hpiece.lower j) (hpiece.upper j) :=
    ⟨hlower_le_x.trans hy.1, hy.2.trans hv_piece.2⟩
  -- Subtract the affine formula at the anchor from the formula at the nearby point.
  rw [hpiece.eq_affine j y hy_piece, hpiece.eq_affine j x hx_piece]
  ring

/-- A piecewise-linear witness provides one anchored affine formula immediately to the left of
every point of `(0,1]`. -/
private lemma piecewiseLinearHasAffineLeftAt
    (hpiece : PiecewiseLinearOnInterval 0 1 π) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ u m : ℝ, u < x ∧
      Set.EqOn π (fun y ↦ π x + m * (y - x)) (Set.Icc u x) := by
  classical
  rcases existsBreakpointFreeRadius hpiece x with ⟨ε, hε, hfree⟩
  let d : ℝ := min (ε / 2) (x / 2)
  let u : ℝ := x - d
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (half_pos hε) (half_pos hx.1)
  have hdε : d < ε := by
    dsimp [d]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hu_unit : u ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [u, d]
      have hd_bound : d ≤ x / 2 := min_le_right _ _
      linarith
    · dsimp [u]
      linarith [hx.2]
  have hu_cover := hpiece.cover hu_unit
  rw [Set.mem_iUnion] at hu_cover
  rcases hu_cover with ⟨j, hu_piece⟩
  have hx_le_upper : x ≤ hpiece.upper j := by
    by_contra hnot
    have hupper_x : hpiece.upper j < x := lt_of_not_ge hnot
    have hupper_unit : hpiece.upper j ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact hu_unit.1.trans hu_piece.2
      · exact hupper_x.le.trans hx.2
    have hupper_break : hpiece.upper j ∈ hpiece.breakpoints := by
      refine Finset.mem_filter.mpr ⟨?_, hupper_unit⟩
      have hj_univ : j ∈ Finset.univ := Finset.mem_univ j
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨j, hj_univ, rfl⟩
    have hupper_near : |hpiece.upper j - x| < ε := by
      rw [abs_of_neg (sub_neg.mpr hupper_x)]
      dsimp [u] at hu_piece
      linarith [hu_piece.2, hdε]
    have hupper_eq := hfree (hpiece.upper j) hupper_break hupper_near
    exact (ne_of_lt hupper_x) hupper_eq
  have hu_lt_x : u < x := by simpa [u] using hd
  have hx_piece : x ∈ Set.Icc (hpiece.lower j) (hpiece.upper j) :=
    ⟨le_trans hu_piece.1 hu_lt_x.le, hx_le_upper⟩
  refine ⟨u, hpiece.slope j, hu_lt_x, ?_⟩
  intro y hy
  have hy_piece : y ∈ Set.Icc (hpiece.lower j) (hpiece.upper j) :=
    ⟨hu_piece.1.trans hy.1, hy.2.trans hx_le_upper⟩
  -- Subtract the affine formula at the anchor from the formula at the nearby point.
  rw [hpiece.eq_affine j y hy_piece, hpiece.eq_affine j x hx_piece]
  ring

/-- A periodic piecewise-linear function has the same pair of affine side slopes at a point and
at its fractional part. -/
lemma hasAffineSidesAt_and_fract_of_periodic
    (hperiodic : Function.Periodic π 1)
    (hpiece : PiecewiseLinearOnInterval 0 1 π) (x : ℝ) :
    ∃ mLeft mRight : ℝ,
      HasAffineSidesAt π x mLeft mRight ∧
        HasAffineSidesAt π (Int.fract x) mLeft mRight := by
  let p : ℝ := Int.fract x
  have hp_nonneg : 0 ≤ p := by
    simp [p]
  have hp_lt_one : p < 1 := by
    simpa [p] using Int.fract_lt_one x
  have hp_sides : ∃ mLeft mRight : ℝ, HasAffineSidesAt π p mLeft mRight := by
    by_cases hp_zero : p = 0
    · have hone_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
        constructor <;> norm_num
      rcases piecewiseLinearHasAffineLeftAt (π := π) hpiece
          (x := (1 : ℝ)) hone_mem with
        ⟨u, mLeft, hu, hleft⟩
      rcases piecewiseLinearHasAffineRightAt (π := π) hpiece
          (x := p) ⟨hp_nonneg, hp_lt_one⟩ with
        ⟨v, mRight, hv, hright⟩
      refine ⟨mLeft, mRight, u - 1, v, ?_, hv, ?_, hright⟩
      · rw [hp_zero]
        linarith
      · intro y hy
        have hy_shift : y + 1 ∈ Set.Icc u 1 := by
          constructor
          · linarith [hy.1]
          · linarith [hy.2, hp_zero]
        have hperiod_y : π (y + 1) = π y := hperiodic y
        have hperiod_zero : π 1 = π 0 := by simpa using hperiodic 0
        have hleft_y := hleft hy_shift
        rw [hp_zero]
        rw [← hperiod_y, hleft_y, hperiod_zero]
        ring
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp_zero)
      rcases piecewiseLinearHasAffineLeftAt (π := π) hpiece
          (x := p) ⟨hp_pos, hp_lt_one.le⟩ with
        ⟨u, mLeft, hu, hleft⟩
      rcases piecewiseLinearHasAffineRightAt (π := π) hpiece
          (x := p) ⟨hp_nonneg, hp_lt_one⟩ with
        ⟨v, mRight, hv, hright⟩
      exact ⟨mLeft, mRight, u, v, hu, hv, hleft, hright⟩
  rcases hp_sides with ⟨mLeft, mRight, u, v, hu, hv, hleft, hright⟩
  let k : ℝ := (Int.floor x : ℝ)
  have hx_decomp : x = p + k := by
    simp [p, k]
  have hperiod_shift (y : ℝ) : π (y + k) = π y := by
    simpa [k] using (hperiodic.int_mul (Int.floor x) y)
  have hx_value : π x = π p := by
    rw [hx_decomp]
    exact hperiod_shift p
  have hx_sides : HasAffineSidesAt π x mLeft mRight := by
    refine ⟨u + k, v + k, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · intro y hy
      have hy_base : y - k ∈ Set.Icc u p := by
        constructor <;> linarith [hy.1, hy.2, hx_decomp]
      have hy_value : π y = π (y - k) := by
        have hshift := hperiod_shift (y - k)
        have hy_arg : y - k + k = y := by ring
        rw [hy_arg] at hshift
        exact hshift
      rw [hy_value, hleft hy_base, hx_value]
      rw [hx_decomp]
      ring
    · intro y hy
      have hy_base : y - k ∈ Set.Icc p v := by
        constructor <;> linarith [hy.1, hy.2, hx_decomp]
      have hy_value : π y = π (y - k) := by
        have hshift := hperiod_shift (y - k)
        have hy_arg : y - k + k = y := by ring
        rw [hy_arg] at hshift
        exact hshift
      rw [hy_value, hright hy_base, hx_value]
      rw [hx_decomp]
      ring
  exact ⟨mLeft, mRight, hx_sides, u, v, hu, hv, hleft, hright⟩

/-- Unequal affine side slopes at a point of `[0,1)` force that point to be an intrinsic
unit-interval breakpoint. -/
lemma isUnitBreakpoint_of_ne_slopes
    (hpiece : PiecewiseLinearOnInterval 0 1 π) {x mLeft mRight : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hsides : HasAffineSidesAt π x mLeft mRight)
    (hne : mLeft ≠ mRight) :
    IsUnitBreakpoint π x := by
  by_contra hnot
  have hx_pos : 0 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    intro hx_zero
    exact hnot (Or.inl hx_zero.symm)
  rcases hasAffineOpenInterval_of_not_isUnitBreakpoint (π := π) hpiece
      ⟨hx_pos, hx.2⟩ hnot with
    ⟨a, b, m, c, ha, hb, hEq⟩
  -- A genuine affine neighborhood has only one slope, contradicting the recorded slope change.
  exact hne (HasAffineSidesAt.slopes_eq_of_eqOn_openInterval hsides ha hb hEq)

end PiecewiseLinearOnInterval
