/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Variance
import ReasLib.Analysis.Complex.ExpTaylor

/-!
# A quadratic bound for characteristic functions

For a square-integrable real random variable with mean zero, the characteristic
function of its law differs from `1` in norm by at most `t ^ 2 / 2` times the
variance at frequency `t`. Integrating the quadratic remainder bound for the
complex exponential gives the estimate because the linear term has integral zero.
-/

public section

open Filter ProbabilityTheory
open scoped ProbabilityTheory

namespace MeasureTheory

/-- For a square-integrable real random variable of mean zero on a probability space,
the norm of its characteristic function minus one at frequency `t` is at most
`t² / 2` times its variance. -/
theorem norm_charFun_map_sub_one_le_of_integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (t : ℝ) :
    ‖charFun (μ.map X) t - 1‖ ≤ (t ^ (2 : ℕ) / 2) * Var[X; μ] := by
  have hKernel : Measurable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) := by
    refine Complex.measurable_exp.comp ?_
    exact (measurable_const.mul Complex.measurable_ofReal).mul_const Complex.I
  have hExpInt : Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I)) μ := by
    refine Integrable.of_bound (hKernel.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun ω ↦ by
      simpa only [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (t * X ω)).le
  have hXInt : Integrable (fun ω ↦ (X ω : ℂ)) μ :=
    (hX.integrable (by norm_num)).ofReal
  have hFactor : (fun ω ↦ Complex.I * (t * X ω : ℝ)) =
      (fun ω ↦ (Complex.I * (t : ℂ)) * (X ω : ℂ)) := by
    funext ω
    simp only [Complex.ofReal_mul, mul_assoc]
  have hLinearInt : Integrable (fun ω ↦ Complex.I * (t * X ω : ℝ)) μ := by
    rw [hFactor]
    exact hXInt.const_mul (Complex.I * (t : ℂ))
  have hLinearZero : ∫ ω, Complex.I * (t * X ω : ℝ) ∂μ = 0 := by
    rw [hFactor, integral_const_mul, integral_complex_ofReal, hmean, Complex.ofReal_zero,
      mul_zero]
  have hExpSubInt : Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I) - 1) μ :=
    hExpInt.sub (integrable_const 1)
  have hRemainder :
      charFun (μ.map X) t - 1 =
        ∫ ω, (Complex.exp (t * X ω * Complex.I) - 1 - Complex.I * (t * X ω : ℝ)) ∂μ := by
    rw [charFun_apply_real, integral_map hX.aemeasurable hKernel.aestronglyMeasurable,
      integral_sub hExpSubInt hLinearInt,
      integral_sub hExpInt (integrable_const 1), hLinearZero, sub_zero]
    simp
  have hPointwise : ∀ᵐ ω ∂μ,
      ‖Complex.exp (t * X ω * Complex.I) - 1 - Complex.I * (t * X ω : ℝ)‖ ≤
        (t ^ (2 : ℕ) / 2) * (X ω) ^ (2 : ℕ) := by
    refine Eventually.of_forall fun ω ↦ ?_
    calc
      _ ≤ |t * X ω| ^ (2 : ℕ) / 2 := by
        simpa [Finset.sum_range_succ, Complex.ofReal_mul, sub_eq_add_neg, add_assoc,
          add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
          norm_exp_mul_I_sub_taylor_sum_le (t * X ω) 2
      _ = _ := by rw [sq_abs, mul_pow]; ring
  rw [hRemainder]
  calc
    _ ≤ ∫ ω, (t ^ (2 : ℕ) / 2) * (X ω) ^ (2 : ℕ) ∂μ :=
      norm_integral_le_of_norm_le (hX.integrable_sq.const_mul _) hPointwise
    _ = (t ^ (2 : ℕ) / 2) * Var[X; μ] := by
      rw [integral_const_mul, variance_of_integral_eq_zero hX.aemeasurable hmean]

end MeasureTheory
