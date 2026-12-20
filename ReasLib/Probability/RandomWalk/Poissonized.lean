/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.PoissonDifference.Asymptotics
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-coordinate returns of a Poissonized lattice walk

For the rate-one Poissonized simple walk in positive dimension `D), the
first coordinate at time `t` has the law of the difference of two independent
Poisson counts with mean `t / (2 * D)`. Its probability of being zero is
`exp (-t / D) * I₀ (t / D)`, where `I₀` is the modified Bessel function
of order zero. Multiplying this probability by the square root of time
gives a limit of `sqrt (D / (2 * π))`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped NNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.PoissonizedSimpleRandomWalk

/-- The law of the first coordinate `Y_t¹` of the rate-one Poissonized simple random walk on
`ℤ^D` started at zero is the difference of two independent Poisson counts of rate `t / (2D)`. -/
@[expose] def firstCoordinateLaw (D : ℕ) [NeZero D] (t : ℝ≥0) : ProbabilityMeasure ℤ :=
  ⟨(poissonDifferencePMF (t / (2 * (D : ℝ≥0))) (t / (2 * (D : ℝ≥0)))).toMeasure,
    inferInstance⟩

/-- The probability `P₀[Y_t¹ = 0]` that the first coordinate of the rate-one Poissonized
simple random walk on `ℤ^D` started at zero is zero at time `t`. -/
@[expose] def firstCoordinateZeroProbability (D : ℕ) [NeZero D] (t : ℝ≥0) : ℝ :=
  (firstCoordinateLaw D t : Measure ℤ).real {0}

private theorem firstCoordinateZeroProbability_eq_poissonDifferenceZeroMass
    (D : ℕ) [NeZero D] (t : ℝ≥0) :
    firstCoordinateZeroProbability D t = poissonDifferenceZeroMass (t / (2 * (D : ℝ≥0))) := by
  rfl

/-- The first-coordinate return probability at time `t` in nonzero dimension `D`
is `exp (-t / D) I₀(t / D)`. -/
theorem firstCoordinateZeroProbability_eq_bessel (D : ℕ) [NeZero D] (t : ℝ≥0) :
    firstCoordinateZeroProbability D t =
      Real.exp (-((t : ℝ) / D)) * I₀ ((t : ℝ) / D) := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  have hRate : 2 * ((t / (2 * (D : ℝ≥0)) : ℝ≥0) : ℝ) = (t : ℝ) / D := by
    push_cast
    field_simp [hD]
  rw [firstCoordinateZeroProbability_eq_poissonDifferenceZeroMass,
    poissonDifferenceZeroMass_eq_bessel, hRate]

/-- For the rate-one Poissonized simple random walk on `ℤ^D` started at zero with `D ≠ 0`,
its first-coordinate return probability is asymptotic to
`(2π / D)^(-1/2) t^(-1/2)` as `t` tends to infinity. -/
theorem firstCoordinateZeroProbability_asymptotic (D : ℕ) [NeZero D] :
    Tendsto
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ ((1 : ℝ) / 2) * firstCoordinateZeroProbability D t)
      atTop (nhds ((2 * Real.pi / D) ^ (-(1 : ℝ) / 2))) := by
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hMap : Tendsto (fun t : ℝ≥0 ↦ t / (D : ℝ≥0)) atTop atTop := by
    apply NNReal.tendsto_coe_atTop.1
    simpa [div_eq_mul_inv, mul_comm] using
      ((NNReal.tendsto_coe_atTop).2 tendsto_id).const_mul_atTop (inv_pos.mpr hDpos)
  have hScaled :=
    (tendsto_sqrt_mul_poissonDifferenceZeroMass.comp hMap).const_mul (Real.sqrt (D : ℝ))
  have hRewrite :
      (fun t : ℝ≥0 ↦ (t : ℝ) ^ ((1 : ℝ) / 2) * firstCoordinateZeroProbability D t) =
      fun t : ℝ≥0 ↦ Real.sqrt (D : ℝ) *
        (Real.sqrt ((t / (D : ℝ≥0) : ℝ≥0) : ℝ) *
          poissonDifferenceZeroMass (t / (D : ℝ≥0) / 2)) := by
    funext t
    have hRate : t / (D : ℝ≥0) / 2 = t / (2 * (D : ℝ≥0)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
    have hSplit :
        Real.sqrt (t : ℝ) = Real.sqrt (D : ℝ) * Real.sqrt ((t / (D : ℝ≥0) : ℝ≥0) : ℝ) := by
      push_cast
      rw [← Real.sqrt_mul hDpos.le, mul_div_cancel₀ _ hDpos.ne']
    rw [firstCoordinateZeroProbability_eq_poissonDifferenceZeroMass,
      hRate, ← Real.sqrt_eq_rpow, hSplit, mul_assoc]
  have hConst :
      Real.sqrt (D : ℝ) * (1 / Real.sqrt (2 * Real.pi)) =
        (2 * Real.pi / D) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), inv_div]
    simp only [div_eq_mul_inv, one_mul]
  rw [hRewrite, ← hConst]
  exact hScaled

end ProbabilityTheory.PoissonizedSimpleRandomWalk
