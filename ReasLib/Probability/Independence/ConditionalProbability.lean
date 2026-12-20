/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Independence and conditional probability of events

Two measurable events are independent exactly when conditioning on one of positive
probability leaves the probability of the other unchanged. If both have positive
probability, this gives equivalent conditional probability identities in both
directions.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]
variable {A B S T : Set Ω}

/-- Under a probability measure, measurable events `S` and `T` are independent if and only if
the conditional probability of `S` given `T` equals the probability of `S`, provided `T`
has positive probability. -/
theorem indepSet_iff_cond_eq
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hPT : 0 < P T) :
    IndepSet S T P ↔ P[S | T] = P S := by
  -- Independence factors the intersection mass. Positive conditioning mass lets us cancel
  -- the normalization from `cond_apply`, and multiplying by that mass reverses the calculation.
  constructor
  · intro hIndep
    have hPT0 : P T ≠ 0 := ne_of_gt hPT
    calc
      P[S | T] = (P T)⁻¹ * P (T ∩ S) := cond_apply hT P S
      _ = (P T)⁻¹ * P (S ∩ T) := by rw [Set.inter_comm]
      _ = (P T)⁻¹ * (P S * P T) := by
        rw [(indepSet_iff_measure_inter_eq_mul hS hT P).1 hIndep]
      _ = P S * ((P T)⁻¹ * P T) := by ac_rfl
      _ = P S := by rw [ENNReal.inv_mul_cancel hPT0 (measure_ne_top P T), mul_one]
  · intro hCond
    rw [indepSet_iff_measure_inter_eq_mul hS hT P]
    calc
      P (S ∩ T) = P (T ∩ S) := by rw [Set.inter_comm]
      _ = P[S | T] * P T := (cond_mul_eq_inter hT S P).symm
      _ = P S * P T := by rw [hCond]

private theorem indepSet_comm (hA : MeasurableSet A) (hB : MeasurableSet B) :
    IndepSet A B P ↔ IndepSet B A P := by
  rw [indepSet_iff_measure_inter_eq_mul hA hB P, indepSet_iff_measure_inter_eq_mul hB hA P,
    Set.inter_comm, mul_comm]

/-- For measurable events `A` and `B` of positive probability under a probability measure, the
following are equivalent: `A` and `B` are independent, `P[A | B] = P A`, and
`P[B | A] = P B`. -/
theorem indepSet_tfae_cond_eq
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hPA : 0 < P A) (hPB : 0 < P B) :
    List.TFAE
      [ IndepSet A B P
      , P[A | B] = P A
      , P[B | A] = P B
      ] := by
  tfae_have 1 ↔ 2 := indepSet_iff_cond_eq P hA hB hPB
  tfae_have 1 ↔ 3 := by
    rw [indepSet_comm P hA hB]
    exact indepSet_iff_cond_eq P hB hA hPA
  tfae_finish

end ProbabilityTheory
