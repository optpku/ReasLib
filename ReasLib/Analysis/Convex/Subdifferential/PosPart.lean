/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Tactic.Linarith

/-!
# Subgradients of the positive part at zero

The subdifferential at zero of `x ↦ max x 0`, viewed as a `WithTop ℝ`-valued
function, is the closed interval `[0, 1]`. Testing a supporting slope at
`-1` and `1` gives the two bounds. Every slope in the interval gives a global
linear lower bound by considering the two signs of the input.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

namespace WithTopConvexAnalysis

/-- The global support inequality for `x ↦ x⁺` forces the slope to
lie in `[0, 1]`. -/
private lemma subgradient_bounds_of_posPart_support {g : ℝ}
    (hg : ∀ x : ℝ, x⁺ ≥ g * x) : 0 ≤ g ∧ g ≤ 1 := by
  constructor
  · -- Test the support inequality at `x = -1` to obtain the lower bound `0 ≤ g`.
    have hminus := hg (-1)
    have hminus' : 0 ≥ g * (-1 : ℝ) := by
      simpa [posPart_eq_ite] using hminus
    linarith
  · -- Test the support inequality at `x = 1` to obtain the upper bound `g ≤ 1`.
    have hplus := hg 1
    have hplus' : 1 ≥ g * (1 : ℝ) := by
      simpa [posPart_eq_ite] using hplus
    linarith

/-- Every slope `g ∈ [0, 1]` supports the positive-part function from
below at the origin. -/
private lemma posPart_support_of_mem_Icc {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x : ℝ, x⁺ ≥ g * x := by
  intro x
  by_cases hx : 0 ≤ x
  · -- On the nonnegative ray, `x⁺ = x`, so it is enough to compare `g * x` with `x`.
    have hmul : g * x ≤ x := by
      have hmul' : g * x ≤ 1 * x := mul_le_mul_of_nonneg_right hg.2 hx
      simpa using hmul'
    simpa [posPart_eq_ite, hx] using hmul
  · -- On the nonpositive ray, `x⁺ = 0`, and `g * x ≤ 0` follows from `g ≥ 0`.
    have hx' : x ≤ 0 := le_of_not_ge hx
    have hmul : g * x ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hg.1 hx'
    simpa [posPart_eq_ite, hx] using hmul

/-- The subdifferential at zero of the real positive-part function, lifted pointwise to
`WithTop ℝ`, is the closed interval `[0, 1]`. -/
public theorem subdifferential_posPart_zero :
    WithTopConvexAnalysis.subdifferential (fun x : ℝ ↦ ((x⁺ : ℝ) : WithTop ℝ)) (0 : ℝ) =
      Set.Icc (0 : ℝ) 1 := by
  ext g
  rw [Set.mem_Icc, mem_subdifferential_coe_real_iff]
  -- The affine support inequality reduces to the scalar slope inequality at zero.
  constructor
  · intro hg
    exact subgradient_bounds_of_posPart_support (fun x ↦ by
      simpa only [sub_zero, posPart_zero, zero_add, Real.inner_apply, mul_comm] using hg x)
  · intro hg x
    simpa only [sub_zero, posPart_zero, zero_add, Real.inner_apply, mul_comm] using
      posPart_support_of_mem_Icc hg x

end WithTopConvexAnalysis
