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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ReasLib.Analysis.Convex.HermiteHadamard
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real exponential interval integrals

This file evaluates the oriented interval integral of a real exponential and its first moment.
-/

public section

namespace intervalIntegral

/-- For a nonzero real slope `c` and arbitrary real endpoints `a` and `b`,
`∫ₐᵇ exp(ct) dt = (exp(cb) - exp(ca)) / c`. -/
lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * t)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have h := integral_comp_mul_left (a := a) (b := b) (fun y : ℝ => Real.exp y) hc
  simpa only [integral_exp, smul_eq_mul, div_eq_inv_mul] using h

/-- The factor of the slope makes the identity valid also at slope zero. -/
lemma integral_mul_exp_mul (c a b : ℝ) :
    (∫ t in a..b, c * Real.exp (c * t)) = Real.exp (c * b) - Real.exp (c * a) := by
  by_cases hc : c = 0
  · simp [hc]
  rw [integral_const_mul, integral_exp_mul hc, mul_div_cancel₀ _ hc]

lemma integral_exp_mul_sub {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (c * (t - a))) = (Real.exp (c * (b - a)) - 1) / c := by
  simpa using (integral_comp_sub_right (a := a) (b := b) (fun t => Real.exp (c * t)) a).trans
    (integral_exp_mul hc _ _)

/-- Exact mass of the exponential kernel, with either sign of c and either
orientation of the interval. -/
lemma integral_mul_exp_neg_mul (c a b : ℝ) :
    (∫ t in a..b, c * Real.exp (-(c * t))) = Real.exp (-(c * a)) - Real.exp (-(c * b)) := by
  simpa only [neg_mul, integral_neg, neg_sub, neg_neg] using
    congrArg Neg.neg (integral_mul_exp_mul (-c) a b)

lemma integral_mul_exp_neg_mul_sub (c a b : ℝ) :
    (∫ t in a..b, c * Real.exp (-(c * (t - a)))) = 1 - Real.exp (-(c * (b - a))) := by
  simpa using (integral_comp_sub_right (a := a) (b := b)
    (fun t => c * Real.exp (-(c * t))) a).trans (integral_mul_exp_neg_mul c _ _)

lemma integral_mul_exp_neg_mul_sub_left (c a b : ℝ) :
    (∫ t in a..b, c * Real.exp (-(c * (b - t)))) = 1 - Real.exp (-(c * (b - a))) := by
  simpa using (integral_comp_sub_left (a := a) (b := b)
    (fun t => c * Real.exp (-(c * t))) b).trans (integral_mul_exp_neg_mul c _ _)

/-- First moment of the exponential kernel on an oriented interval. -/
lemma integral_mul_mul_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ t in a..b, c * t * Real.exp (-c * t)) =
      -(b + 1 / c) * Real.exp (-c * b) - (-(a + 1 / c) * Real.exp (-c * a)) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun t => -(t + 1 / c) * Real.exp (-c * t))
    (fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) a b)
  apply ((((hasDerivAt_id' t).add_const (1 / c)).neg).mul
    (((hasDerivAt_id' t).const_mul (-c)).exp)).congr_deriv
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- Midpoint and trapezoid bounds for any real exponential. -/
lemma integral_exp_mul_bounds (c : ℝ) {a b : ℝ} (h : a ≤ b) :
    (b - a) * Real.exp (c * ((a + b) / 2)) ≤ (∫ t in a..b, Real.exp (c * t)) ∧
      (∫ t in a..b, Real.exp (c * t)) ≤
        (b - a) * ((Real.exp (c * a) + Real.exp (c * b)) / 2) := by
  have hc : ConvexOn ℝ (Set.Icc a b) (fun t => Real.exp (c * t)) :=
    (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ c)).subset
      (fun _ _ => Set.mem_univ _) (convex_Icc _ _)
  exact hc.hermiteHadamard h (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- A uniform estimate for exponentially damped energies with a nonnegative shift.
For d > 0 and intervals of length at least 1/d the bound d T is attained at c = 0. -/
lemma add_mul_integral_exp_neg_le {c d T : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    (d + c) * (∫ t in (0 : ℝ)..T, Real.exp (-(2 * c * t))) ≤
      max (d * T) ((1 + d * T) / 2) := by
  have h := (integral_exp_mul_bounds (-(2 * c)) hT).2
  simp only [neg_mul, mul_zero, sub_zero, Real.exp_zero] at h
  have he := integral_mul_exp_neg_mul (2 * c) 0 T
  rw [integral_const_mul, mul_zero, neg_zero, Real.exp_zero] at he
  have e₀ := Real.exp_pos (-(2 * c * T))
  have e₁ : Real.exp (-(2 * c * T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rcases le_total (d * T) 1 with hdt | hdt
  · refine le_trans ?_ (le_max_right _ _)
    linarith only [he, mul_le_mul_of_nonneg_left h hd,
      mul_le_mul_of_nonneg_right hdt e₀.le]
  · refine le_trans ?_ (le_max_left _ _)
    linarith only [he, mul_le_mul_of_nonneg_left h hd,
      mul_le_mul_of_nonneg_left e₁ (sub_nonneg.mpr hdt)]

end intervalIntegral
