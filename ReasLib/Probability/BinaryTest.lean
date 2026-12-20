/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.ConditionalProbability
import Mathlib.Tactic.NormNum

/-!
# Posterior probabilities for a binary test

Bayes' rule gives the probability of a defect conditional on an alarm or on
its absence. For a defect prior of `1 / 50`, sensitivity `19 / 20`, and
false-alarm rate `1 / 10`, the posterior probabilities are `19 / 117` after an
alarm and `1 / 883` after no alarm.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

namespace ProbabilityTheory.BinaryTest

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}

private theorem oneSubPrior :
    (1 : ENNReal) - (1 : ENNReal) / 50 = (49 : ENNReal) / 50 := by
  rw [show ((1 : ENNReal) / 50) = (((1 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((49 : ENNReal) / 50) = (((49 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  exact_mod_cast
    (show (1 : NNReal) - (1 : NNReal) / 50 = (49 : NNReal) / 50 by
      apply NNReal.coe_inj.mp
      have h : (1 : NNReal) / 50 ≤ 1 := by
        exact_mod_cast (show (1 : ℝ) / 50 ≤ 1 by norm_num)
      rw [NNReal.coe_sub h]
      norm_num)

private theorem oneSubSensitivity :
    (1 : ENNReal) - (19 : ENNReal) / 20 = (1 : ENNReal) / 20 := by
  rw [show ((19 : ENNReal) / 20) = (((19 : NNReal) / 20 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 20) = (((1 : NNReal) / 20 : NNReal) : ENNReal) by simp]
  exact_mod_cast
    (show (1 : NNReal) - (19 : NNReal) / 20 = (1 : NNReal) / 20 by
      apply NNReal.coe_inj.mp
      have h : (19 : NNReal) / 20 ≤ 1 := by
        exact_mod_cast (show (19 : ℝ) / 20 ≤ 1 by norm_num)
      rw [NNReal.coe_sub h]
      norm_num)

private theorem oneSubFalseAlarmRate :
    (1 : ENNReal) - (1 : ENNReal) / 10 = (9 : ENNReal) / 10 := by
  rw [show ((1 : ENNReal) / 10) = (((1 : NNReal) / 10 : NNReal) : ENNReal) by simp]
  rw [show ((9 : ENNReal) / 10) = (((9 : NNReal) / 10 : NNReal) : ENNReal) by simp]
  exact_mod_cast
    (show (1 : NNReal) - (1 : NNReal) / 10 = (9 : NNReal) / 10 by
      apply NNReal.coe_inj.mp
      have h : (1 : NNReal) / 10 ≤ 1 := by
        exact_mod_cast (show (1 : ℝ) / 10 ≤ 1 by norm_num)
      rw [NNReal.coe_sub h]
      norm_num)

private theorem alarmWeightedSum :
    (19 : ENNReal) / 20 * ((1 : ENNReal) / 50) + (1 : ENNReal) / 10 * ((49 : ENNReal) / 50) =
      (117 : ENNReal) / 1000 := by
  rw [show ((19 : ENNReal) / 20) = (((19 : NNReal) / 20 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 50) = (((1 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 10) = (((1 : NNReal) / 10 : NNReal) : ENNReal) by simp]
  rw [show ((49 : ENNReal) / 50) = (((49 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((117 : ENNReal) / 1000) = (((117 : NNReal) / 1000 : NNReal) : ENNReal) by simp]
  exact_mod_cast
    (show
      (19 : NNReal) / 20 * ((1 : NNReal) / 50) + (1 : NNReal) / 10 * ((49 : NNReal) / 50) =
        (117 : NNReal) / 1000 by
      apply NNReal.coe_inj.mp
      norm_num)

private theorem noAlarmWeightedSum :
    (1 : ENNReal) / 20 * ((1 : ENNReal) / 50) + (9 : ENNReal) / 10 * ((49 : ENNReal) / 50) =
      (883 : ENNReal) / 1000 := by
  rw [show ((1 : ENNReal) / 20) = (((1 : NNReal) / 20 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 50) = (((1 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((9 : ENNReal) / 10) = (((9 : NNReal) / 10 : NNReal) : ENNReal) by simp]
  rw [show ((49 : ENNReal) / 50) = (((49 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((883 : ENNReal) / 1000) = (((883 : NNReal) / 1000 : NNReal) : ENNReal) by simp]
  exact_mod_cast
    (show
      (1 : NNReal) / 20 * ((1 : NNReal) / 50) + (9 : NNReal) / 10 * ((49 : NNReal) / 50) =
        (883 : NNReal) / 1000 by
      apply NNReal.coe_inj.mp
      norm_num)

private theorem alarmBayesValue :
    ((117 : ENNReal) / 1000)⁻¹ * ((19 : ENNReal) / 20) * ((1 : ENNReal) / 50) =
      (19 : ENNReal) / 117 := by
  rw [show ((117 : ENNReal) / 1000) = (((117 : NNReal) / 1000 : NNReal) : ENNReal) by simp]
  rw [show ((19 : ENNReal) / 20) = (((19 : NNReal) / 20 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 50) = (((1 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((19 : ENNReal) / 117) = (((19 : NNReal) / 117 : NNReal) : ENNReal) by simp]
  rw [show ((((117 : NNReal) / 1000 : NNReal) : ENNReal)⁻¹) =
      ((((117 : NNReal) / 1000 : NNReal)⁻¹ : NNReal) : ENNReal) by
      simpa using (ENNReal.coe_inv (by norm_num : ((117 : NNReal) / 1000 : NNReal) ≠ 0)).symm]
  exact_mod_cast
    (show ((117 : NNReal) / 1000)⁻¹ * ((19 : NNReal) / 20) * ((1 : NNReal) / 50) =
        (19 : NNReal) / 117 by
      apply NNReal.coe_inj.mp
      norm_num)

private theorem noAlarmBayesValue :
    ((883 : ENNReal) / 1000)⁻¹ * ((1 : ENNReal) / 20) * ((1 : ENNReal) / 50) =
      (1 : ENNReal) / 883 := by
  rw [show ((883 : ENNReal) / 1000) = (((883 : NNReal) / 1000 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 20) = (((1 : NNReal) / 20 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 50) = (((1 : NNReal) / 50 : NNReal) : ENNReal) by simp]
  rw [show ((1 : ENNReal) / 883) = (((1 : NNReal) / 883 : NNReal) : ENNReal) by simp]
  rw [show ((((883 : NNReal) / 1000 : NNReal) : ENNReal)⁻¹) =
      ((((883 : NNReal) / 1000 : NNReal)⁻¹ : NNReal) : ENNReal) by
      simpa using (ENNReal.coe_inv (by norm_num : ((883 : NNReal) / 1000 : NNReal) ≠ 0)).symm]
  exact_mod_cast
    (show ((883 : NNReal) / 1000)⁻¹ * ((1 : NNReal) / 20) * ((1 : NNReal) / 50) =
        (1 : NNReal) / 883 by
      apply NNReal.coe_inj.mp
      norm_num)

private theorem nondefect_prob
    (hB : MeasurableSet B) (hB_prob : P B = (1 : ENNReal) / 50) :
    P Bᶜ = (49 : ENNReal) / 50 := by
  rw [prob_compl_eq_one_sub hB, hB_prob]
  exact oneSubPrior

private theorem alarm_prob
    (hB : MeasurableSet B) (hB_prob : P B = (1 : ENNReal) / 50)
    (h_alarm_if_defective : P[A | B] = (19 : ENNReal) / 20)
    (h_false_alarm : P[A | Bᶜ] = (1 : ENNReal) / 10) :
    P A = (117 : ENNReal) / 1000 := by
  rw [← cond_add_cond_compl_eq hB P, h_alarm_if_defective, h_false_alarm, hB_prob,
    nondefect_prob P hB hB_prob]
  exact alarmWeightedSum

private theorem no_alarm_given_defect
    (hA : MeasurableSet A) (hB_prob : P B = (1 : ENNReal) / 50)
    (h_alarm_if_defective : P[A | B] = (19 : ENNReal) / 20) :
    P[Aᶜ | B] = (1 : ENNReal) / 20 := by
  have hB_nonzero : P B ≠ 0 := by
    rw [hB_prob]
    norm_num
  rw [cond_compl_eq_one_sub P hA hB_nonzero, h_alarm_if_defective]
  exact oneSubSensitivity

private theorem no_alarm_given_nondefect
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB_prob : P B = (1 : ENNReal) / 50)
    (h_false_alarm : P[A | Bᶜ] = (1 : ENNReal) / 10) :
    P[Aᶜ | Bᶜ] = (9 : ENNReal) / 10 := by
  have hB_compl_nonzero : P Bᶜ ≠ 0 := by
    rw [nondefect_prob P hB hB_prob]
    norm_num
  rw [cond_compl_eq_one_sub P hA hB_compl_nonzero, h_false_alarm]
  exact oneSubFalseAlarmRate

private theorem no_alarm_prob
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB_prob : P B = (1 : ENNReal) / 50)
    (h_alarm_if_defective : P[A | B] = (19 : ENNReal) / 20)
    (h_false_alarm : P[A | Bᶜ] = (1 : ENNReal) / 10) :
    P Aᶜ = (883 : ENNReal) / 1000 := by
  rw [← cond_add_cond_compl_eq hB P, no_alarm_given_defect P hA
      hB_prob h_alarm_if_defective, no_alarm_given_nondefect P hA hB hB_prob
      h_false_alarm, hB_prob, nondefect_prob P hB hB_prob]
  exact noAlarmWeightedSum

/-- For measurable alarm and defect events `A` and `B` under a probability measure `P`,
a defect prior `P B = 1 / 50`, sensitivity `P[A | B] = 19 / 20`, and false-alarm rate
`P[A | Bᶜ] = 1 / 10` give posterior defect probability `P[B | A] = 19 / 117`. -/
theorem defect_given_alarm
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB_prob : P B = (1 : ENNReal) / 50)
    (h_alarm_if_defective : P[A | B] = (19 : ENNReal) / 20)
    (h_false_alarm : P[A | Bᶜ] = (1 : ENNReal) / 10) :
    P[B | A] = (19 : ENNReal) / 117 := by
  rw [cond_eq_inv_mul_cond_mul hA hB P, alarm_prob P hB
      hB_prob h_alarm_if_defective h_false_alarm, h_alarm_if_defective, hB_prob]
  exact alarmBayesValue

/-- For measurable alarm and defect events `A` and `B` under a probability measure `P`,
a defect prior `P B = 1 / 50`, sensitivity `P[A | B] = 19 / 20`, and false-alarm rate
`P[A | Bᶜ] = 1 / 10` give posterior defect probability `P[B | Aᶜ] = 1 / 883`. -/
theorem defect_given_no_alarm
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB_prob : P B = (1 : ENNReal) / 50)
    (h_alarm_if_defective : P[A | B] = (19 : ENNReal) / 20)
    (h_false_alarm : P[A | Bᶜ] = (1 : ENNReal) / 10) :
    P[B | Aᶜ] = (1 : ENNReal) / 883 := by
  rw [cond_eq_inv_mul_cond_mul hA.compl hB P,
    no_alarm_prob P hA hB hB_prob
      h_alarm_if_defective h_false_alarm,
    no_alarm_given_defect P hA hB_prob h_alarm_if_defective, hB_prob]
  exact noAlarmBayesValue

end ProbabilityTheory.BinaryTest
