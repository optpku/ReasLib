/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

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
import ReasLib.Analysis.SpecialFunctions.ExponentialIntegrals
import ReasLib.Analysis.SpecialFunctions.SinhBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Exponential bounds for the polar integral

An exponential bounds the real power of the polar quadratic on the unit interval.
Integrating this comparison transfers a lower bound on the polar integral to the
exponential integral. Two evaluations express that integral in terms of the hyperbolic sine
and the endpoint values, yielding a rational bound on `B` and a logarithmic bound on `α`.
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

open Real

variable {B : ℝ}

/-- For `0 < α` and `B < 2`, the unit interval integral of the exponential with
exponent `α * (-1 + (2 - B) * t)` is `exp (-u) * (sinh h / h)`, where
`u = α * B / 2` and `h = α * (2 - B) / 2`. -/
lemma integral_polar_exp_eq_sinh (hα : 0 < α) (hB : B < 2) :
    (∫ t in (0 : ℝ)..1, exp (α * (-1 + (2 - B) * t)))
      = exp (-(α * B / 2)) * (sinh (α * (2 - B) / 2) / (α * (2 - B) / 2)) := by
  have hBpos : 0 < 2 - B := sub_pos.mpr hB
  have hkpos : 0 < α * (2 - B) := mul_pos hα hBpos
  have hrw : ∀ t : ℝ, α * (-1 + (2 - B) * t) = -α + α * (2 - B) * t := by
    intro t; ring
  simp only [hrw, Real.exp_add]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_exp_mul hkpos.ne' 0 1]
  simp only [mul_zero, Real.exp_zero]
  have hEF : exp (-(α * B / 2)) = exp (-α) * exp (α * (2 - B) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq : exp (α * (2 - B) * 1) = exp (α * (2 - B) / 2) * exp (α * (2 - B) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : exp (-(α * (2 - B) / 2)) = (exp (α * (2 - B) / 2))⁻¹ := Real.exp_neg _
  have hF : exp (α * (2 - B) / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.sinh_eq, hEF, hsq, hneg]
  field_simp [hα.ne', hBpos.ne', hF]

/-- For `0 < α` and `B < 2`, the unit interval integral of the exponential with
exponent `α * (-1 + (2 - B) * t)` is the difference of its endpoint values divided
by the slope `α * (2 - B)`. -/
lemma integral_polar_exp_eq_sub (hα : 0 < α) (hB : B < 2) :
    (∫ t in (0 : ℝ)..1, exp (α * (-1 + (2 - B) * t)))
      = (exp (α * (1 - B)) - exp (-α)) / (α * (2 - B)) := by
  have hBpos : 0 < 2 - B := sub_pos.mpr hB
  have hkpos : 0 < α * (2 - B) := mul_pos hα hBpos
  have hrw : ∀ t : ℝ, α * (-1 + (2 - B) * t) = -α + α * (2 - B) * t := by
    intro t; ring
  simp only [hrw, Real.exp_add]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_exp_mul hkpos.ne' 0 1]
  simp only [mul_zero, Real.exp_zero]
  have hsum : exp (-α) * exp (α * (2 - B) * 1) = exp (α * (1 - B)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hsum]
  field_simp [hα.ne', hBpos.ne']

/-- For `0 < α`, if the unit interval integral of `exp (α * (-1 + (2 - B) * t))`
is at least one, then `B < 2`. For `B ≥ 2` the integrand is bounded above by
`exp (-α) < 1`. -/
lemma beta_lt_two (hα : 0 < α)
    (hlt : 1 ≤ ∫ t in (0 : ℝ)..1, exp (α * (-1 + (2 - B) * t))) : B < 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hmono : (∫ t in (0 : ℝ)..1, exp (α * (-1 + (2 - B) * t)))
      ≤ ∫ _t in (0 : ℝ)..1, exp (-α) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun t : ℝ =>
        exp (α * (-1 + (2 - B) * t))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun _ : ℝ => exp (-α)).intervalIntegrable _ _) ?_
    intro u hu
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (mul_nonneg hα.le hu.1) (sub_nonneg.2 hcon)]
  have hval : (∫ _t in (0 : ℝ)..1, exp (-α)) = exp (-α) := by simp
  have hone : exp (-α) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  rw [hval] at hmono
  linarith

/-- For `0 < α` and `0 ≤ B`, if the unit interval integral of
`exp (α * (-1 + (2 - B) * t))` is at least one, then `B ≤ α / (3 + α)`. -/
theorem beta_le (hα : 0 < α) (hB0 : 0 ≤ B)
    (hlt : 1 ≤ ∫ t in (0 : ℝ)..1, exp (α * (-1 + (2 - B) * t))) : B ≤ α / (3 + α) := by
  have hB2 : B < 2 := beta_lt_two hα hlt
  rw [integral_polar_exp_eq_sinh hα hB2] at hlt
  set u : ℝ := α * B / 2 with hudef
  set h : ℝ := α * (2 - B) / 2 with hhdef
  have hhpos : 0 < h := by
    rw [hhdef]
    have : 0 < 2 - B := by linarith
    positivity
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  -- `1 ≤ e^{-u} sinh h / h` is `e^u ≤ sinh h / h`
  have h1 : exp u ≤ sinh h / h := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos u)] at hlt
    linarith
  have h2 : u ≤ Real.log (sinh h / h) := by
    rw [← Real.log_exp u]
    exact Real.log_le_log (Real.exp_pos u) h1
  have h3 : u ≤ Real.sqrt (h ^ 2 + 9) - 3 := h2.trans (Real.log_sinh_div_le hhpos)
  -- Square using nonnegativity and substitute `h = α - u`.
  have hhu : h = α - u := by rw [hhdef, hudef]; ring
  have hsq : Real.sqrt (h ^ 2 + 9) ^ 2 = h ^ 2 + 9 := Real.sq_sqrt (by positivity)
  have h4 : (u + 3) ^ 2 ≤ h ^ 2 + 9 := by
    have hnn : (0 : ℝ) ≤ u + 3 := by linarith
    rw [← hsq]
    exact (sq_le_sq₀ hnn (Real.sqrt_nonneg _)).2 (by linarith)
  have h5 : u * (6 + 2 * α) ≤ α ^ 2 := by rw [hhu] at h4; nlinarith [h4]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 + α)]
  rw [hudef] at h5
  apply (mul_le_mul_iff_right₀ hα).mp
  nlinarith only [h5]

/-- For `0 < α` and `B ≤ 1`, if the unit interval integral of
`exp (α * (-1 + (2 - B) * t))` is at least one, then `log α ≤ α * (1 - B)`.
The endpoint evaluation gives `exp (α * (1 - B)) ≥ α * (2 - B) + exp (-α) > α`. -/
theorem log_le_alpha_mul (hα : 0 < α) (hB1 : B ≤ 1)
    (hlt : 1 ≤ ∫ t in (0 : ℝ)..1, exp (α * (-1 + (2 - B) * t))) :
    Real.log α ≤ α * (1 - B) := by
  have hB2 : B < 2 := by linarith
  rw [integral_polar_exp_eq_sub hα hB2] at hlt
  have hden : (0 : ℝ) < α * (2 - B) := by
    have : (0 : ℝ) < 2 - B := by linarith
    positivity
  rw [le_div_iff₀ hden, one_mul] at hlt
  have hge : α ≤ α * (2 - B) := by nlinarith
  have hlt' : α < exp (α * (1 - B)) := by
    have := Real.exp_pos (-α)
    linarith
  exact (Real.log_le_iff_le_exp hα).2 hlt'.le

end Sendov.Classical
