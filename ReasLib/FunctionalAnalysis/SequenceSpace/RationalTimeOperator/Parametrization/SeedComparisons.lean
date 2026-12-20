/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Parametrization.SeedSchedule
import ReasLib.Analysis.Normed.LorentzCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Negative-coordinate comparisons for scheduled Lorentz points

The scheduled detector points satisfy cross comparisons with a half-line and
its twice-direction anchor under bounds on the negative coordinates of the
base and direction.
-/

public section

namespace Lorentz

/-- The negative coordinate of `z + p • v` lies in the backward cone from time one
when the negative coordinates of `z` and `v` have norm at most `1 / 64` and `p ≤ 1 / 2`. -/
theorem norm_negativeCoordinate_halfLine_le (z v : parametrizedSubspace axisDirection)
    (hz : ‖negativeCoordinate axisDirection seed_axis_ne_zero z‖ ≤ 1 / 64)
    (hv : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64)
    (p : ℝ) (hp : p ≤ 1 / 2) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v)‖ ≤ 1 - p := by
  rw [map_add, map_smul]
  exact affine_halfLine_mem_pastCone_of_small_base
    (z := (0, negativeCoordinate axisDirection seed_axis_ne_zero z))
    (v := (0, negativeCoordinate axisDirection seed_axis_ne_zero v)) hz hv hp

/-- The negative-coordinate distance between `z + p • v` and the scheduled point `seedPoint n`
is at most `|p - seedTime n|` when `p ≤ 1 / 2` and both base and direction have
negative-coordinate norm at most `1 / 64`. -/
theorem norm_negativeCoordinate_halfLine_sub_seedPoint_le (z v : parametrizedSubspace axisDirection)
    (hz : ‖negativeCoordinate axisDirection seed_axis_ne_zero z‖ ≤ 1 / 64)
    (hv : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64)
    (p : ℝ) (hp : p ≤ 1 / 2) (n : ℕ) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v) -
      negativeCoordinate axisDirection seed_axis_ne_zero (seedPoint n)‖ ≤ |p - seedTime n| := by
  have ha := norm_negativeCoordinate_halfLine_le z v hz hv p hp
  have hb := norm_negativeCoordinate_seedPoint_lt n
  have hc := seedRadius_lt_time_sub_one n
  have ht := norm_sub_le
    (negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v))
    (negativeCoordinate axisDirection seed_axis_ne_zero (seedPoint n))
  have hg : seedTime n - p ≤ |p - seedTime n| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- The anchor `2 • v` has negative-coordinate norm at most `1 / 32` when the negative
coordinate of `v` has norm at most `1 / 64`. -/
theorem norm_negativeCoordinate_two_smul_le (v : parametrizedSubspace axisDirection)
    (hv : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero ((2 : ℝ) • v)‖ ≤ 1 / 32 := by
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  norm_num
  linarith

/-- The negative-coordinate distance between `z + p • v` and the anchor `2 • v` is at most
`|p - 2|` when `p ≤ 1 / 2` and both base and direction have negative-coordinate norm
at most `1 / 64`. -/
theorem norm_negativeCoordinate_halfLine_sub_two_smul_le (z v : parametrizedSubspace axisDirection)
    (hz : ‖negativeCoordinate axisDirection seed_axis_ne_zero z‖ ≤ 1 / 64)
    (hv : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64)
    (p : ℝ) (hp : p ≤ 1 / 2) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v) -
      negativeCoordinate axisDirection seed_axis_ne_zero ((2 : ℝ) • v)‖ ≤ |p - 2| := by
  have ha := norm_negativeCoordinate_halfLine_le z v hz hv p hp
  have hb := norm_negativeCoordinate_two_smul_le v hv
  have ht := norm_sub_le
    (negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v))
    (negativeCoordinate axisDirection seed_axis_ne_zero ((2 : ℝ) • v))
  rw [abs_of_nonpos (by linarith : p - 2 ≤ 0)]
  linarith

/-- The negative-coordinate distance between the scheduled point `seedPoint n` and the
anchor `2 • v` is at most `|seedTime n - 2|` when the negative coordinate of `v`
has norm at most `1 / 64`. -/
theorem norm_negativeCoordinate_seedPoint_sub_two_smul_le (v : parametrizedSubspace axisDirection)
    (hv : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64) (n : ℕ) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero (seedPoint n) -
      negativeCoordinate axisDirection seed_axis_ne_zero ((2 : ℝ) • v)‖ ≤ |seedTime n - 2| := by
  have ha := norm_negativeCoordinate_seedPoint_lt n
  have hb := seedRadius_le_one_div_128 n
  have hc := norm_negativeCoordinate_two_smul_le v hv
  have hd := (seedTime_bounds n).2
  have ht := norm_sub_le
    (negativeCoordinate axisDirection seed_axis_ne_zero (seedPoint n))
    (negativeCoordinate axisDirection seed_axis_ne_zero ((2 : ℝ) • v))
  rw [abs_of_nonpos (by linarith : seedTime n - 2 ≤ 0)]
  linarith

/-- If the negative coordinate of `v` has norm at most `1 / 64`, the negative-coordinate
distance between `z + p • v` and `z + q • v` is at most `|p - q|` for all real `p` and `q`. -/
theorem norm_negativeCoordinate_halfLine_sub_halfLine_le (z v : parametrizedSubspace axisDirection)
    (hv : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 / 64)
    (p q : ℝ) :
    ‖negativeCoordinate axisDirection seed_axis_ne_zero (z + p • v) -
      negativeCoordinate axisDirection seed_axis_ne_zero (z + q • v)‖ ≤ |p - q| := by
  simp only [map_add, map_smul]
  have hvone : ‖negativeCoordinate axisDirection seed_axis_ne_zero v‖ ≤ 1 := by linarith
  exact affine_halfLine_norm_sub_le_abs_sub
    (z := (0, negativeCoordinate axisDirection seed_axis_ne_zero z))
    (v := (0, negativeCoordinate axisDirection seed_axis_ne_zero v)) hvone

end Lorentz
