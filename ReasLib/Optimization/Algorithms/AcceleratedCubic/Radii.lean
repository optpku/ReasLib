/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Tests
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Rational weights for the cubic estimating sequence

All radius coefficients and both tangent tests are checked in real arithmetic.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic

namespace RadialStep

/-- Coefficient of the trial inequality at step k. -/
def weight (k : ℕ) : ℝ := ((k:ℝ)+1)*(k+2)/(k+3)^2

/-- Cumulative loss allowed per unit of the cubed radius. -/
def loss : ℕ → ℝ
  | 5 => 0.073
  | 6 => 0.193
  | 7 => 0.29
  | 8 => 0.368
  | 9 => 0.432
  | 10 => 0.487
  | 11 => 0.535
  | 12 => 0.577
  | 13 => 0.614
  | 14 => 0.648
  | _ => 0

private theorem step_2 :
    RadialStep (weight 2) (loss 2) (loss 3) := by
  apply Test.step (m := 0.64) (n := 1.3) (y := 0.3691) (v := 0.5) (w := 0) (z := 0)
  norm_num [Test, weight, loss]

private theorem step_3 :
    RadialStep (weight 3) (loss 3) (loss 4) := by
  apply Test.step (m := 1.26) (n := 0.94) (y := 0.4018) (v := 0.5) (w := 0) (z := 0)
  norm_num [Test, weight, loss]

private theorem step_4 :
    RadialStep (weight 4) (loss 4) (loss 5) := by
  apply Test.step (m := 0.82) (n := 1.04) (y := 0.4251) (v := 0.5) (w := 0) (z := 0)
  norm_num [Test, weight, loss]

private theorem step_5 :
    RadialStep (weight 5) (loss 5) (loss 6) := by
  apply Test.step (m := 0.74) (n := 1.02) (y := 0.4494) (v := 0.54) (w := 0.04) (z := 0)
  norm_num [Test, weight, loss]

private theorem step_6 :
    RadialStep (weight 6) (loss 6) (loss 7) := by
  apply Test.step (m := 1.08) (n := 0.82) (y := 0.4791) (v := 0.56) (w := 0.1) (z := 0)
  norm_num [Test, weight, loss]

private theorem step_7 :
    RadialStep (weight 7) (loss 7) (loss 8) := by
  apply Test.step (m := 0.6) (n := 1.02) (y := 0.5028) (v := 1.72) (w := 0.14) (z := 0.0086)
  norm_num [Test, weight, loss]

private theorem step_8 :
    RadialStep (weight 8) (loss 8) (loss 9) := by
  apply Test.step (m := 0.78) (n := 0.9) (y := 0.5262) (v := 1.4) (w := 0.18) (z := 0.0154)
  norm_num [Test, weight, loss]

private theorem step_9 :
    RadialStep (weight 9) (loss 9) (loss 10) := by
  apply Test.step (m := 1.1) (n := 0.7) (y := 0.5461) (v := 1.04) (w := 0.22) (z := 0.0219)
  norm_num [Test, weight, loss]

private theorem step_10 :
    RadialStep (weight 10) (loss 10) (loss 11) := by
  apply Test.step (m := 0.88) (n := 0.8) (y := 0.5684) (v := 0.68) (w := 0.26) (z := 0.0329)
  norm_num [Test, weight, loss]

private theorem step_11 :
    RadialStep (weight 11) (loss 11) (loss 12) := by
  apply Test.step (m := 1.02) (n := 0.7) (y := 0.589) (v := 0.92) (w := 0.28) (z := 0.0397)
  norm_num [Test, weight, loss]

private theorem step_12 :
    RadialStep (weight 12) (loss 12) (loss 13) := by
  apply Test.step (m := 0.96) (n := 0.72) (y := 0.6104) (v := 1.02) (w := 0.3) (z := 0.0488)
  norm_num [Test, weight, loss]

private theorem step_13 :
    RadialStep (weight 13) (loss 13) (loss 14) := by
  apply Test.step (m := 0.64) (n := 0.9) (y := 0.6271) (v := 1.04) (w := 0.32) (z := 0.0591)
  norm_num [Test, weight, loss]

theorem checked (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 13) :
    RadialStep (weight j) (loss j) (loss (j+1)) := by
  interval_cases j
  · exact step_2
  · exact step_3
  · exact step_4
  · exact step_5
  · exact step_6
  · exact step_7
  · exact step_8
  · exact step_9
  · exact step_10
  · exact step_11
  · exact step_12
  · exact step_13

theorem small (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 6) :
    loss j ≤ 0.194 ∧ weight j ≤ 0.692 := by
  interval_cases j <;> norm_num [loss, weight]

theorem long (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 13) :
    loss j ≤ 0.615 ∧ weight j ≤ 0.821 := by
  interval_cases j <;> norm_num [loss, weight]

end RadialStep

end AcceleratedCubic
