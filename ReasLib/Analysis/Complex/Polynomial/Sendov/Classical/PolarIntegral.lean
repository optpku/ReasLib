/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarQuadratic
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.Algebra.Order.Ring.Quadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Exponential bounds for the polar integral

An exponential bounds the real power of the polar quadratic on the unit interval.
Integrating this comparison transfers a lower bound on the polar integral to the
exponential integral.
-/

public section

namespace Sendov.Classical

open MeasureTheory

/-- On `[0, 1]`, the polar quadratic lies below its affine chord for every real
radius `a` and direction parameter `x`. The gap is exactly
`(1 - a ^ 2) ^ 2 * (t - t ^ 2)`, which vanishes at both endpoints. -/
lemma Ppolar_le_lin {t : ℝ} (a x : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Ppolar a x t ≤
      1 + (1 - a ^ 2) * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t) := by
  have hid : 1 + (1 - a ^ 2) * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t) -
      Ppolar a x t = (1 - a ^ 2) ^ 2 * (t - t ^ 2) := by
    simp only [Ppolar, Real.normalizedQuadratic_one]
    ring
  nlinarith [mul_nonneg (sq_nonneg (1 - a ^ 2)) (mul_nonneg ht0 (sub_nonneg.2 ht1))]

variable {n : ℕ} {a x t α : ℝ}

/-- For `2 ≤ n`, `x ^ 2 ≤ 1`, and `α = M n * (1 - a ^ 2) / 2`,
the polar quadratic raised to `((n : ℝ) - 1) / 2` on `[0, 1]` is bounded by
`exp (α * (-1 + (2 - β(1)) * t))`, where `β(1) = 1 - 2 * a * x + a ^ 2`. -/
lemma Ppolar_rpow_le (hn : 2 ≤ n) (hx : x ^ 2 ≤ 1) (hα : α = M n * (1 - a ^ 2) / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Ppolar a x t ^ (((n : ℝ) - 1) / 2)
      ≤ Real.exp (α * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t)) := by
  have hM : (0 : ℝ) < M n := M_pos hn
  have he : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    simp only [M] at hM
    linarith
  set y : ℝ := (1 - a ^ 2) * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t)
    with hy
  have h1 : Ppolar a x t ≤ Real.exp y := by
    refine le_trans (Ppolar_le_lin a x ht0 ht1) ?_
    have := Real.add_one_le_exp y
    linarith
  have h2 : Ppolar a x t ^ (((n : ℝ) - 1) / 2) ≤
      Real.exp y ^ (((n : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow (Ppolar_nonneg hx a t) h1 he
  refine h2.trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  simp only [M] at hα
  rw [hy, hα]
  ring

/-- For `2 ≤ n`, `x ^ 2 ≤ 1`, and `α = M n * (1 - a ^ 2) / 2`,
a lower bound of one on the integral over `[0, 1]` of the polar quadratic raised to
`((n : ℝ) - 1) / 2` implies the same lower bound on the integral of
`exp (α * (-1 + (2 - β(1)) * t))`, where `β(1) = 1 - 2 * a * x + a ^ 2`.
Both integrands are continuous and the exponential bounds the real power pointwise. -/
theorem polar_exp (hn : 2 ≤ n) (hx : x ^ 2 ≤ 1) (hα : α = M n * (1 - a ^ 2) / 2)
    (hpolar : 1 ≤ ∫ t in (0 : ℝ)..1, Ppolar a x t ^ (((n : ℝ) - 1) / 2)) :
    1 ≤ ∫ t in (0 : ℝ)..1,
      Real.exp (α * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t)) := by
  have hM : (0 : ℝ) < M n := M_pos hn
  have he : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    simp only [M] at hM
    linarith
  have hc1 : Continuous fun t : ℝ => Ppolar a x t ^ (((n : ℝ) - 1) / 2) :=
    (Real.continuous_rpow_const he).comp (continuous_Ppolar a x)
  have hc2 : Continuous fun t : ℝ =>
      Real.exp (α * (-1 + (2 - Real.normalizedQuadratic (a * x) (a ^ 2) 1) * t)) := by fun_prop
  refine hpolar.trans (intervalIntegral.integral_mono_on (by norm_num)
    (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) ?_)
  intro u hu
  exact Ppolar_rpow_le hn hx hα hu.1 hu.2

end Sendov.Classical
