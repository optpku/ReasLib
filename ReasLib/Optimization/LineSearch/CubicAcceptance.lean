/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.Goldstein
public import ReasLib.Optimization.LineSearch.Wolfe
import Mathlib.Tactic.NormNum

/-!
# Line-search acceptance for a cubic profile

For the profile `φ(t) = -2t³ + 21t² - 60t + 50`, the module evaluates
the objective and slope at zero and at the trial length `1 / 2`. These
values verify Armijo sufficient decrease and the Goldstein condition with
coefficient `1 / 10`, and weak Wolfe acceptance with curvature coefficient
`4 / 5`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

namespace LineSearch.CubicAcceptance

/-- The real cubic profile `φ(t) = -2 t^3 + 21 t^2 - 60 t + 50`. -/
@[expose]
def profile : ℝ → ℝ :=
  fun t ↦ -2 * t ^ 3 + 21 * t ^ 2 - 60 * t + 50

/-- The quadratic slope `φ'(t) = -6 t^2 + 42 t - 60` of the cubic profile. -/
@[expose]
def slope : ℝ → ℝ :=
  fun t ↦ -6 * t ^ 2 + 42 * t - 60

/-- The cubic profile takes the value `50` at the origin. -/
theorem profile_zero : profile 0 = 50 := by
  norm_num [profile]

/-- The cubic profile takes the value `25` at `t = 1 / 2`. -/
theorem profile_half : profile (1 / 2 : ℝ) = 25 := by
  norm_num [profile]

/-- The slope of the cubic profile at the origin is `-60`. -/
theorem slope_zero : slope 0 = -60 := by
  norm_num [slope]

/-- The slope of the cubic profile at `t = 1 / 2` is `-81 / 2`. -/
theorem slope_half : slope (1 / 2 : ℝ) = -81 / 2 := by
  norm_num [slope]

/-- The cubic profile at the trial step `1 / 2` satisfies Armijo sufficient decrease
with coefficient `ρ = 1 / 10` and initial slope `slope 0`. -/
theorem half_armijo :
    goldsteinSufficientDecrease profile (slope 0) (1 / 10 : ℝ) (1 / 2 : ℝ) := by
  rw [goldsteinSufficientDecrease, profile_half, profile_zero, slope_zero]
  norm_num

/-- The trial step `1 / 2` satisfies the Goldstein condition for the cubic profile
with coefficient `ρ = 1 / 10` and initial slope `slope 0`. -/
theorem half_goldstein :
    LineSearch.Goldstein.IsAcceptable profile (slope 0) (1 / 10 : ℝ) (1 / 2 : ℝ) := by
  rw [LineSearch.Goldstein.IsAcceptable.iff, GoldsteinParameters,
    profile_half, profile_zero, slope_zero]
  norm_num

/-- The trial step `1 / 2` satisfies the weak Wolfe–Powell condition for the cubic
profile and its quadratic slope with coefficients `ρ = 1 / 10` and `σ = 4 / 5`. -/
theorem half_weak_wolfe :
    WolfePowellCondition profile slope (1 / 10 : ℝ) (4 / 5 : ℝ) (1 / 2 : ℝ) := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · rw [profile_half, profile_zero, slope_zero]
    norm_num
  · rw [slope_zero, slope_half]
    norm_num

end LineSearch.CubicAcceptance
