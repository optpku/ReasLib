/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recovering the atom at zero from Laplace integrals

For a nonnegative random variable on a finite measure space, the functions
`exp (-n * Z)` converge pointwise to the indicator of the zero fiber.
Dominated convergence shows that their integrals tend to the mass of that
fiber as the natural parameter `n` tends to infinity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

public section

open Filter
open scoped Topology

namespace Real

/-- For a nonnegative state `x`, the Laplace factors `exp (-(n * x))`
converge to the indicator of `x = 0` as `n` tends to infinity. -/
theorem tendsto_exp_neg_nat_mul_zeroIndicator (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * x))) atTop
      (nhds (if x = 0 then 1 else 0)) := by
  by_cases hx0 : x = 0
  · -- If `x = 0`, every Laplace factor is exactly `1`.
    simp [hx0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [ite_eq_right hx0]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hxpos)

end Real

namespace MeasureTheory

variable {Ω : Type*}

/-- The integral of the zero-fiber indicator is the real measure of that fiber,
provided the fiber is null-measurable. -/
theorem integral_zeroIndicator_eq_measureReal
    [MeasurableSpace Ω] (μ : Measure Ω) (Zt : Ω → NNReal)
    (hA_nullMeas : NullMeasurableSet {ω | Zt ω = 0} μ) :
    ∫ ω, (if Zt ω = 0 then 1 else 0 : ℝ) ∂μ = μ.real {ω | Zt ω = 0} := by
  -- Proof comment: rewrite the indicator function as a set indicator and then use the standard
  -- set-integral formula for the constant integrand `1`.
  calc
    ∫ ω, (if Zt ω = 0 then 1 else 0 : ℝ) ∂μ
        = ∫ ω, Set.indicator {ω | Zt ω = 0} (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            by_cases hω : Zt ω = 0 <;> simp [hω]
    _ = ∫ ω in {ω | Zt ω = 0}, (1 : ℝ) ∂μ := by
          rw [MeasureTheory.integral_indicator₀ hA_nullMeas]
    _ = μ.real {ω | Zt ω = 0} := by
          rw [MeasureTheory.setIntegral_const]
          simp

/-- For an almost everywhere measurable nonnegative map on a finite measure space,
the natural-parameter Laplace integrals converge to the real measure of its zero fiber. -/
theorem tendsto_integral_exp_neg_nat_mul_atTop
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → NNReal)
    (hZ : AEMeasurable Z μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-((n : ℝ) * (Z ω : ℝ))) ∂μ) atTop
      (𝓝 (μ.real {ω | Z ω = 0})) := by
  have hzero : NullMeasurableSet {ω | Z ω = 0} μ :=
    hZ.nullMeasurableSet_preimage (measurableSet_singleton 0)
  rw [← integral_zeroIndicator_eq_measureReal μ Z hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro n
    exact ((hZ.coe_nnreal_real.const_mul (n : ℝ)).neg.exp).aestronglyMeasurable
  · simp
  · intro n
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
  · filter_upwards with ω
    simpa only [NNReal.coe_eq_zero] using
      Real.tendsto_exp_neg_nat_mul_zeroIndicator (Z ω : ℝ) (NNReal.coe_nonneg _)

end MeasureTheory
