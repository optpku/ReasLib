/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.Polar.Normalized.Dynamics

/-!
# Rational two-cycles for polar DFP

Two angular coefficients and a positive root separation parametrize states
exchanged by the corresponding leading stages.
-/

public section
noncomputable section

namespace DFP.Polar.RationalCycle

/-- The root separation, both reciprocal denominators, and their difference are positive. -/
structure IsRegular (a b ν : ℝ) : Prop where
  /-- The two roots have positive separation. -/
  nu_pos : 0 < ν
  /-- The even reciprocal denominator is positive. -/
  even_gap_pos : 0 < a - ν
  /-- The odd reciprocal denominator is positive. -/
  odd_gap_pos : 0 < b + ν
  /-- The odd reciprocal denominator exceeds the even one. -/
  difference_pos : 0 < b + ν - (a - ν)

/-- A positive root separation and a positive even gap strictly below the odd gap
give a regular rational cycle. -/
def IsRegular.ofPositiveGaps {a b ν : ℝ} (hν : 0 < ν) (he : 0 < a - ν)
    (heo : a - ν < b + ν) : IsRegular a b ν :=
  ⟨hν, he, lt_trans he heo, sub_pos.mpr heo⟩

/-- The common diagonal coordinate of the two rational states. -/
@[expose] def gamma (a b ν : ℝ) : ℝ := (b + ν - (a - ν)) / (ν * (a - ν) * (b + ν))

/-- The even root of the cycle, with the odd reciprocal denominator in its numerator. -/
@[expose] def lambdaEven (a b ν : ℝ) : ℝ := ν * (b + ν) / (b + ν - (a - ν))

/-- The odd root of the cycle, with the even reciprocal denominator in its numerator. -/
@[expose] def lambdaOdd (a b ν : ℝ) : ℝ := ν * (a - ν) / (b + ν - (a - ν))

/-- The even state has coordinates `(γ, γ * λ, 1 + γ * λ ^ 2)` for the even root `λ`. -/
@[expose] def evenState (a b ν : ℝ) : ℝ × ℝ × ℝ :=
  (gamma a b ν, gamma a b ν * lambdaEven a b ν, 1 + gamma a b ν * lambdaEven a b ν ^ 2)

/-- The odd state has coordinates `(γ, γ * λ, 1 + γ * λ ^ 2)` for the odd root `λ`. -/
@[expose] def oddState (a b ν : ℝ) : ℝ × ℝ × ℝ :=
  (gamma a b ν, gamma a b ν * lambdaOdd a b ν, 1 + gamma a b ν * lambdaOdd a b ν ^ 2)

/-- The even root exceeds the odd root by the separation parameter on the regular branch. -/
theorem lambdaEven_sub_lambdaOdd {a b ν : ℝ} (h : IsRegular a b ν) :
    lambdaEven a b ν - lambdaOdd a b ν = ν := by
  unfold lambdaEven lambdaOdd
  field_simp [h.difference_pos.ne']

/-- The even off-diagonal coordinate is the reciprocal of `a - ν` on the regular branch. -/
theorem gamma_mul_lambdaEven {a b ν : ℝ} (h : IsRegular a b ν) :
    gamma a b ν * lambdaEven a b ν = 1 / (a - ν) := by
  unfold gamma lambdaEven
  field_simp [h.nu_pos.ne', h.even_gap_pos.ne', h.odd_gap_pos.ne', h.difference_pos.ne']

/-- The odd off-diagonal coordinate is the reciprocal of `b + ν` on the regular branch. -/
theorem gamma_mul_lambdaOdd {a b ν : ℝ} (h : IsRegular a b ν) :
    gamma a b ν * lambdaOdd a b ν = 1 / (b + ν) := by
  unfold gamma lambdaOdd
  field_simp [h.nu_pos.ne', h.even_gap_pos.ne', h.odd_gap_pos.ne', h.difference_pos.ne']

/-- The stage with angular coefficient `a` sends the regular even state to the odd state. -/
theorem evenToOdd {a b ν : ℝ} (h : IsRegular a b ν) :
    Normalized.leadingStage a (evenState a b ν) = oddState a b ν := by
  have hs : (1 + gamma a b ν * lambdaEven a b ν ^ 2) /
      (gamma a b ν * lambdaEven a b ν) - a = lambdaOdd a b ν := by
    rw [sub_eq_iff_eq_add, pow_two, ← mul_assoc, gamma_mul_lambdaEven h]
    apply (div_eq_iff (one_div_ne_zero h.even_gap_pos.ne')).2
    field_simp [h.even_gap_pos.ne']
    linarith [lambdaEven_sub_lambdaOdd h]
  simp only [Normalized.leadingStage_apply, evenState, oddState, hs]

/-- The stage with angular coefficient `b` sends the regular odd state to the even state. -/
theorem oddToEven {a b ν : ℝ} (h : IsRegular a b ν) :
    Normalized.leadingStage b (oddState a b ν) = evenState a b ν := by
  have hs : (1 + gamma a b ν * lambdaOdd a b ν ^ 2) /
      (gamma a b ν * lambdaOdd a b ν) - b = lambdaEven a b ν := by
    rw [sub_eq_iff_eq_add, pow_two, ← mul_assoc, gamma_mul_lambdaOdd h]
    apply (div_eq_iff (one_div_ne_zero h.odd_gap_pos.ne')).2
    field_simp [h.odd_gap_pos.ne']
    linarith [lambdaEven_sub_lambdaOdd h]
  simp only [Normalized.leadingStage_apply, oddState, evenState, hs]

end DFP.Polar.RationalCycle
