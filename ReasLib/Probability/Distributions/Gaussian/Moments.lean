/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Moments of the standard Gaussian

The odd moments of the standard Gaussian vanish by symmetry. Its moment of
order `2k` is `(2k)! / (2^k k!)`, the odd double factorial. The even moment
is computed by integrating the Gaussian density on the positive half-line and
using the Gamma integral. The formulas also apply to random variables with the
standard Gaussian law.
-/

public section

open MeasureTheory ProbabilityTheory

noncomputable section

universe v

variable {Ω' : Type v} [MeasurableSpace Ω']
variable {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}

namespace ProbabilityTheory

/-- Standard Gaussian odd moments vanish. -/
theorem gaussianReal_odd_moments_eq_zero (hY : HasLaw Y (gaussianReal 0 1) P') :
    ∀ k : ℕ,
      ∫ ω, Y ω ^ (2 * k + 1) ∂P' = 0 := by
  intro k
  let γ : Measure ℝ := gaussianReal (0 : ℝ) (1 : NNReal)
  have htransport :
      ∫ ω, Y ω ^ (2 * k + 1) ∂P' = ∫ x, x ^ (2 * k + 1) ∂γ := by
    -- Proof comment: move the odd moment to the standard Gaussian law carried by `Y`.
    simpa [γ, Function.comp] using
      (hY.integral_comp
        (f := fun x : ℝ ↦ x ^ (2 * k + 1))
        ((continuous_pow _).aestronglyMeasurable))
  have hsymm : γ.map (fun x : ℝ ↦ -x) = γ := by
    simpa [γ] using
      (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal)))
  have hEq :
      ∫ x, x ^ (2 * k + 1) ∂γ = ∫ x, (-x) ^ (2 * k + 1) ∂γ := by
    -- Proof comment: reflecting the centered Gaussian leaves its law unchanged.
    calc
      ∫ x, x ^ (2 * k + 1) ∂γ
          = ∫ x, x ^ (2 * k + 1) ∂Measure.map (fun x : ℝ ↦ -x) γ := by
              simpa [hsymm]
      _ = ∫ x, (-x) ^ (2 * k + 1) ∂γ := by
            rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  have hNeg :
      ∫ x, (-x) ^ (2 * k + 1) ∂γ = -∫ x, x ^ (2 * k + 1) ∂γ := by
    -- Proof comment: the integrand is odd, so negation flips the sign of the integral.
    have hfun :
        (fun x : ℝ ↦ (-x) ^ (2 * k + 1)) = fun x ↦ -x ^ (2 * k + 1) := by
      funext x
      calc
        (-x) ^ (2 * k + 1) = (((-1 : ℝ) * x) ^ (2 * k + 1)) := by
          congr 1
          ring
        _ = (-1 : ℝ) ^ (2 * k + 1) * x ^ (2 * k + 1) := by rw [mul_pow]
        _ = (-1 : ℝ) * x ^ (2 * k + 1) := by
              rw [pow_add, pow_mul]
              norm_num
        _ = -x ^ (2 * k + 1) := by ring
    rw [hfun, MeasureTheory.integral_neg]
  have hzero : ∫ x, x ^ (2 * k + 1) ∂γ = 0 := by
    linarith [hEq.trans hNeg]
  exact htransport.trans hzero

/-- The Gaussian factorial ratio agrees with the odd double
factorial. -/
private theorem gaussianEvenFactorialRatio_eq_oddDoubleFactorial (k : ℕ) :
    (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ)) =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) := by
  cases k with
  | zero =>
      -- Proof comment: the zeroth even moment constant is `1`, which matches `(-1)‼ = 1`.
      norm_num
  | succ k =>
      have hfacNat :
          Nat.factorial (2 * (k + 1)) =
            Nat.doubleFactorial (2 * (k + 1)) * Nat.doubleFactorial (2 * k + 1) := by
        -- Proof comment: normalize `(2k + 2)!` through the canonical factorial/double-factorial
        -- identity at the odd predecessor `2k + 1`.
        simpa [two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.succ_eq_add_one,
          mul_add, add_mul] using Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      have hfac :
          ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) =
            (Nat.doubleFactorial (2 * (k + 1)) : ℝ) *
              (Nat.doubleFactorial (2 * k + 1) : ℝ) := by
        exact_mod_cast hfacNat
      have hdouble :
          (Nat.doubleFactorial (2 * (k + 1)) : ℝ) =
            ((2 : ℝ) ^ (k + 1)) * (Nat.factorial (k + 1) : ℝ) := by
        -- Proof comment: the even double factorial is exactly `2^(k+1) * (k+1)!`.
        exact_mod_cast (Nat.doubleFactorial_two_mul (k + 1))
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      rw [hfac, hdouble]
      field_simp

/-- The Gamma-form scalar from the positive-half-line Gaussian moment
normalizes to the half factorial-ratio coefficient. -/
private theorem gaussianHalfLineGammaScalar_eq_halfFactorialRatio (k : ℕ) :
    (Real.sqrt (2 * Real.pi))⁻¹ *
        (((1 / 2 : ℝ) ^ (-(((2 * k : ℝ) + 1) / 2))) * (1 / 2 : ℝ) *
          Real.Gamma ((k : ℝ) + 1 / 2)) =
      (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ (k + 1)) * (Nat.factorial k : ℝ)) := by
  -- Proof comment: rewrite the Gamma value at `k + 1/2`, convert the target coefficient to the
  -- odd double-factorial form divided by `2`, and then simplify the remaining square-root scalar.
  rw [Real.Gamma_nat_add_half k]
  have hratioHalf :
      (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ (k + 1)) * (Nat.factorial k : ℝ)) =
        (Nat.doubleFactorial (2 * k - 1) : ℝ) / 2 := by
    calc
      (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ (k + 1)) * (Nat.factorial k : ℝ))
          = ((Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ))) / 2 := by
              rw [pow_succ']
              field_simp
      _ = (Nat.doubleFactorial (2 * k - 1) : ℝ) / 2 := by
            rw [gaussianEvenFactorialRatio_eq_oddDoubleFactorial]
  rw [hratioHalf]
  have hpow :
      ((1 / 2 : ℝ) ^ (-(((2 * k : ℝ) + 1) / 2))) = (2 : ℝ) ^ (((2 * k : ℝ) + 1) / 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  have hpowSplit :
      (2 : ℝ) ^ (((2 * k : ℝ) + 1) / 2) = (2 : ℝ) ^ k * Real.sqrt 2 := by
    rw [show (((2 * k : ℝ) + 1) / 2) = (k : ℝ) + 1 / 2 by ring]
    rw [Real.rpow_add (by positivity)]
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hpow, hpowSplit]
  have hsqrt :
      Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [mul_comm, Real.sqrt_mul (show 0 ≤ Real.pi by positivity)]
    ring
  rw [hsqrt]
  have hsqrtTwo_ne : Real.sqrt (2 : ℝ) ≠ 0 := by
    exact Real.sqrt_ne_zero'.2 (by positivity)
  have hsqrtPi_ne : Real.sqrt Real.pi ≠ 0 := by
    exact Real.sqrt_ne_zero'.2 Real.pi_pos
  field_simp [hsqrtTwo_ne, hsqrtPi_ne]

/-- The positive-half-line contribution of the `2k`th standard
Gaussian moment is exactly half of the factorial-ratio constant. -/
private theorem gaussianEvenMomentIntegral_Ioi_eq_halfFactorialRatio (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * gaussianPDFReal 0 1 x =
      (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ (k + 1)) * (Nat.factorial k : ℝ)) := by
  have hq : (-1 : ℝ) < (2 * k : ℝ) := by
    nlinarith
  -- Proof comment: rewrite the density integral into the standard Gamma-form integral on
  -- `Ioi 0`, then discharge the remaining constant with the dedicated scalar bridge.
  calc
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * gaussianPDFReal 0 1 x
        = ∫ x in Set.Ioi (0 : ℝ),
            (Real.sqrt (2 * Real.pi))⁻¹ *
              (x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ))) := by
              rw [gaussianPDFReal_def]
              refine setIntegral_congr_fun measurableSet_Ioi ?_
              intro x hx
              -- Proof comment: on the positive half-line, the Gaussian density is exactly the
              -- scalar multiple of `x^(2k) * exp (-(1/2) * x^2)` used by the Gamma integral.
              calc
                x ^ (2 * k) * ((√(2 * Real.pi * ↑1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ↑1)))
                    = (√(2 * Real.pi))⁻¹ * (x ^ (2 * k) * Real.exp (-(1 / 2) * x ^ 2)) := by
                        field_simp
                        ring
                _ = (Real.sqrt (2 * Real.pi))⁻¹ *
                      (x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ))) := by
                        rw [← Real.rpow_natCast x (2 * k), ← Real.rpow_natCast x 2]
                        rfl
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ)) := by
            rw [integral_const_mul]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (((1 / 2 : ℝ) ^ (-(((2 * k : ℝ) + 1) / 2))) * (1 / 2 : ℝ) *
            Real.Gamma (((2 * k : ℝ) + 1) / 2)) := by
            have hInt :=
              integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (2 * k : ℝ))
                (b := (1 / 2 : ℝ)) zero_lt_two hq (by positivity)
            have hExp : (((-1 : ℝ) + -(2 * k : ℝ)) / 2) = -(((2 * k : ℝ) + 1) / 2) := by
              ring
            congr 1
            simpa [hExp] using hInt
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (((1 / 2 : ℝ) ^ (-(((2 * k : ℝ) + 1) / 2))) * (1 / 2 : ℝ) *
            Real.Gamma ((k : ℝ) + 1 / 2)) := by
            congr 2
            ring
    _ = (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ (k + 1)) * (Nat.factorial k : ℝ)) := by
          rw [gaussianHalfLineGammaScalar_eq_halfFactorialRatio]

/-- The even moments of the standard Gaussian density are the
factorial-ratio constants `(2k)! / (2^k k!)`. -/
theorem integral_pow_even_standardGaussian (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) =
      (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ)) := by
  -- Proof comment: rewrite the Gaussian expectation as a density integral, then use evenness to
  -- reduce the whole-line integral to twice the positive-half-line integral.
  have hpdf_abs : ∀ x : ℝ, gaussianPDFReal 0 1 |x| = gaussianPDFReal 0 1 x := by
    intro x
    simp [ProbabilityTheory.gaussianPDFReal_def, sq_abs]
  calc
    ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1)
        = ∫ x : ℝ, x ^ (2 * k) * gaussianPDFReal 0 1 x := by
            simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
              (ProbabilityTheory.integral_gaussianReal_eq_integral_smul
                (μ := (0 : ℝ)) (v := (1 : NNReal))
                (f := fun x : ℝ ↦ x ^ (2 * k)) one_ne_zero)
    _ = ∫ x : ℝ, (fun y : ℝ ↦ y ^ (2 * k) * gaussianPDFReal 0 1 y) |x| := by
          refine integral_congr_ae ?_
          filter_upwards with x
          have hpow_abs : x ^ (2 * k) = |x| ^ (2 * k) := by
            calc
              x ^ (2 * k) = (x ^ 2) ^ k := by rw [← pow_mul]
              _ = (|x| ^ 2) ^ k := by rw [sq_abs]
              _ = |x| ^ (2 * k) := by rw [pow_mul]
          rw [hpow_abs, hpdf_abs x]
    _ = 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * gaussianPDFReal 0 1 x := by
          simpa using
            (integral_comp_abs
              (f := fun y : ℝ ↦ y ^ (2 * k) * gaussianPDFReal 0 1 y))
    _ = 2 *
          ((Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ (k + 1)) * (Nat.factorial k : ℝ))) := by
          rw [gaussianEvenMomentIntegral_Ioi_eq_halfFactorialRatio]
    _ = (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ)) := by
          rw [pow_succ']
          field_simp

end ProbabilityTheory

/-- Standard Gaussian even moments are the factorial-ratio constants
`(2k)! / (2^k k!)`. -/
theorem gaussianReal_even_moments_eq_factorial_ratio (hY : HasLaw Y (gaussianReal 0 1) P') :
    ∀ k : ℕ,
      ∫ ω, Y ω ^ (2 * k) ∂P' =
        (Nat.factorial (2 * k) : ℝ) / (((2 : ℝ) ^ k) * (Nat.factorial k : ℝ)) := by
  intro k
  have htransport :
      ∫ ω, Y ω ^ (2 * k) ∂P' = ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) := by
    -- Proof comment: transport the even moment along the law identity supplied by `hY`.
    simpa [Function.comp] using
      (hY.integral_comp
        (f := fun x : ℝ ↦ x ^ (2 * k))
        ((continuous_pow _).aestronglyMeasurable))
  exact htransport.trans (ProbabilityTheory.integral_pow_even_standardGaussian k)
