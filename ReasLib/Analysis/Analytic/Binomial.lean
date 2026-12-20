/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Binomial
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# The binomial series on the complex unit disk

For a real exponent and a complex argument `x` of norm less than one, the
generalized binomial series sums to the principal complex power of `1 + x`.
Replacing `x` by `-x` and taking exponent `-1/2` gives a series for the
reciprocal of the principal square root of `1 - x`. Its coefficient of
degree `n` is the central binomial coefficient divided by `4^n`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 3.
-/

namespace Complex

/-- Evaluating the binomial formal multilinear series on a constant tuple gives the
generalized binomial coefficient times the corresponding power. -/
private theorem binomialSeries_apply_const_ofReal {α : ℝ} {x : ℂ} (n : ℕ) :
    (binomialSeries ℂ (α : ℂ)) n (fun _ : Fin n ↦ x) = Ring.choose (α : ℂ) n * x ^ n := by
  -- The multilinear term is the scalar coefficient times the product of the constant tuple.
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- For a real exponent `α` and `‖x‖ < 1`, the generalized binomial series sums to
the principal complex power `(1 + x)^α`. -/
public theorem hasSum_one_add_cpow_ofReal {α : ℝ} {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose (α : ℂ) k * x ^ k) ((1 + x) ^ (α : ℂ)) := by
  -- The analytic power series theorem applies on the open unit ball around `0`.
  have hx' : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hx
  -- Evaluate the formal series at `x` and rewrite each term into the standard binomial shape.
  have hseries :=
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum_sub hx'
  refine hseries.congr_fun ?_
  intro n
  simpa only [sub_zero] using (binomialSeries_apply_const_ofReal (α := α) (x := x) n).symm

/-- Substituting `-x` into the binomial series at exponent `-1/2` makes the coefficient
of `x^n` the central binomial coefficient divided by `4^n`. -/
private theorem choose_neg_half_mul_neg_pow {x : ℂ} (n : ℕ) :
    Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n * (-x) ^ n =
      (Nat.choose (2 * n) n : ℂ) * (4 : ℂ)⁻¹ ^ n * x ^ n := by
  -- Separate the sign from `(-x)^n`, then rewrite the signed coefficient.
  rw [show (-x) = (-1 : ℂ) * x by ring, mul_pow]
  rw [← mul_assoc, ReasLib.choose_neg_half_mul_neg_one_pow]

end Complex

/-- The series with coefficients given by the central binomial coefficients divided by `4^n`
sums to the reciprocal of the principal square root of `1 - x` on the open unit disk. -/
public theorem inverse_sqrt_one_sub_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℂ) * (4 : ℂ)⁻¹ ^ n * x ^ n)
      (1 / Complex.sqrt (1 - x)) := by
  -- Specialize the generalized binomial series at `-x` with exponent `-1/2`.
  have hspecial :
      HasSum
        (fun n : ℕ ↦ Ring.choose (((-((1 : ℝ) / 2) : ℝ) : ℂ)) n * (-x) ^ n)
        ((1 + -x) ^ (((-((1 : ℝ) / 2) : ℝ) : ℂ))) := by
    simpa using Complex.hasSum_one_add_cpow_ofReal (α := -((1 : ℝ) / 2)) (x := -x) (by simpa using hx)
  -- Rewrite the summand termwise into the central-binomial form.
  have hcoeff :
      HasSum
        (fun n : ℕ ↦ (Nat.choose (2 * n) n : ℂ) * (4 : ℂ)⁻¹ ^ n * x ^ n)
        ((1 + -x) ^ (((-((1 : ℝ) / 2) : ℝ) : ℂ))) := by
    refine hspecial.congr_fun ?_
    intro n
    exact (Complex.choose_neg_half_mul_neg_pow (x := x) n).symm
  -- The value is exactly the reciprocal of the principal square root.
  have hexponent : (((-((1 : ℝ) / 2) : ℝ) : ℂ)) = -(2⁻¹ : ℂ) := by
    simp [one_div]
  rw [hexponent, Complex.cpow_neg] at hcoeff
  simpa only [sub_eq_add_neg, Complex.sqrt, one_div] using hcoeff
