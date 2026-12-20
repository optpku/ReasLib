/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import ReasLib.Analysis.Complex.LogSeries

/-!
# The Fourier sine series of a sawtooth

For `0 < y < 2`, the ordered partial sums of `sin(nπy) / (nπ)` over positive
integers `n` converge to `(1 - y) / 2`. The proof takes the imaginary part of
the complex logarithm series at `exp(iπy)` and evaluates the principal argument
of `1 - exp(iπy)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

open scoped Topology

namespace Real

/-- The half-angle `π y / 2` stays in `(0, π)` when `y ∈ (0, 2)`. -/
private lemma pi_mul_half_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    Real.pi * y / 2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
  -- The source interval `(0, 2)` scales into `(0, π)` because `π > 0`.
  constructor
  · nlinarith [hy.1, Real.pi_pos]
  · nlinarith [hy.2, Real.pi_pos]

/-- The half-angle radius `2 sin(π y / 2)` is positive for `y ∈ (0, 2)`. -/
private lemma two_sin_pi_mul_half_pos {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    0 < 2 * Real.sin (Real.pi * y / 2) := by
  -- The half-angle lies in `(0, π)`, so the sine factor is strictly positive.
  have hy' : Real.pi * y / 2 ∈ Set.Ioo (0 : ℝ) Real.pi := pi_mul_half_mem_Ioo hy
  have hsin : 0 < Real.sin (Real.pi * y / 2) := Real.sin_pos_of_mem_Ioo hy'
  linarith

/-- The angle `π y / 2 - π / 2` lies in the principal interval `(-π, π]`
for `y ∈ (0, 2)`. -/
private lemma pi_mul_half_sub_pi_div_two_mem_Ioc {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    Real.pi * y / 2 - Real.pi / 2 ∈ Set.Ioc (-Real.pi) Real.pi := by
  -- The half-angle lies between zero and `π` before subtracting `π / 2`.
  constructor
  · have hy0 : 0 ≤ y := hy.1.le
    nlinarith [Real.pi_pos]
  · nlinarith [hy.2, Real.pi_pos]

/-- For `y ∈ (0, 2)`, the angle `π y / 2 - π / 2` lies in the interval of
length `2π` with left endpoint `-π`, open on the left and closed on the right. -/
private lemma pi_mul_half_sub_pi_div_two_mem_Ioc_periodic {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    Real.pi * y / 2 - Real.pi / 2 ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
  -- This is the same principal-interval fact, rewritten with endpoint `-π + 2π`.
  simpa [sub_eq_add_neg, two_mul, add_assoc, add_left_comm] using
    pi_mul_half_sub_pi_div_two_mem_Ioc hy

/-- The `(n + 1)`st sine coefficient is the imaginary part of the
matching complex exponential harmonic term. -/
private lemma im_exp_pow_succ_div (y : ℝ) (n : ℕ) :
    Complex.im (Complex.exp (Real.pi * y * Complex.I) ^ (n + 1) / (n + 1 : ℂ)) =
      Real.sin ((n + 1 : ℝ) * Real.pi * y) / (n + 1 : ℝ) := by
  -- Move the real denominator outside the imaginary-part map so the remaining term is a pure
  -- exponential on the unit circle.
  rw [div_eq_mul_inv,
    show ((n + 1 : ℂ)⁻¹) = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    mul_comm, Complex.im_ofReal_mul]
  -- Rewrite the power as one exponential at frequency `(n + 1) π y`.
  rw [show Complex.exp (Real.pi * y * Complex.I) ^ (n + 1) =
      Complex.exp (((n + 1 : ℝ) * Real.pi * y) * Complex.I) by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Complex.exp_nat_mul (Real.pi * y * Complex.I) (n + 1)).symm]
  -- The imaginary part of `exp (θ I)` is exactly `sin θ`.
  rw [show (Complex.exp (((n + 1 : ℝ) * Real.pi * y) * Complex.I)).im =
      Real.sin ((n + 1 : ℝ) * Real.pi * y) by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        Complex.exp_ofReal_mul_I_im ((n + 1 : ℝ) * Real.pi * y)]
  ring

/-- The real sine partial sums are the imaginary parts of the complex
harmonic partial sums divided by `π`. -/
private lemma sine_partialSum_eq_im_exp_harmonic (y : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * Real.pi * y) / ((n + 1 : ℝ) * Real.pi) =
      Complex.im (∑ n ∈ Finset.range (N + 1), Complex.exp (Real.pi * y * Complex.I) ^ n / (n : ℂ)) /
        Real.pi := by
  -- Peel off the zero term on the complex side; it vanishes because `1 / 0 = 0` in `ℂ`.
  have him :
      Complex.im
        (∑ n ∈ Finset.range (N + 1), Complex.exp (Real.pi * y * Complex.I) ^ n / (n : ℂ)) =
        ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℝ) * Real.pi * y) / (n + 1 : ℝ) := by
    rw [Finset.sum_range_succ']
    simp
    -- Identify each summand with the previous helper and then sum termwise.
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [im_exp_pow_succ_div]
  -- Divide the already-matched imaginary-part identity by `π` to recover the textbook scaling.
  have hdiv := congrArg (fun r : ℝ ↦ r / Real.pi) him.symm
  simpa [div_eq_mul_inv, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hdiv

end Real

namespace Complex

/-- The real part of `1 - exp(x I)` is `1 - cos x`. -/
private lemma one_sub_exp_ofReal_mul_I_re (x : ℝ) :
    Complex.re (1 - Complex.exp (x * Complex.I)) = 1 - Real.cos x := by
  -- Project to the real part and use the standard unit-circle exponential formula.
  simp [Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `1 - exp(x I)` is `-sin x`. -/
private lemma one_sub_exp_ofReal_mul_I_im (x : ℝ) :
    Complex.im (1 - Complex.exp (x * Complex.I)) = -Real.sin x := by
  -- Project to the imaginary part and use the standard unit-circle exponential formula.
  simp [Complex.exp_ofReal_mul_I_im]

/-- For real `x`, `1 - exp(x I)` is the product of the signed factor `2 sin(x / 2)`
and the unit-circle phase at `x / 2 - π / 2`. -/
private lemma one_sub_exp_ofReal_mul_I_eq_polar (x : ℝ) :
    1 - Complex.exp (x * Complex.I) =
      (((2 * Real.sin (x / 2) : ℝ) : ℂ)) *
        (Real.cos (x / 2 - Real.pi / 2) + Real.sin (x / 2 - Real.pi / 2) * Complex.I) := by
  refine Complex.ext ?_ ?_
  · -- The real parts both simplify to the half-angle formula for `1 - cos x`.
    rw [one_sub_exp_ofReal_mul_I_re]
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have hx : x = 2 * (x / 2) := by
      ring
    rw [hx, Real.cos_two_mul_eq_one_sub]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero, zero_add]
    ring
  · -- The imaginary parts both simplify to the half-angle formula for `- sin x`.
    rw [one_sub_exp_ofReal_mul_I_im]
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have hx : x = 2 * (x / 2) := by
      ring
    rw [hx, Real.sin_two_mul]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, add_zero, mul_zero, zero_add]
    ring

/-- For real `y`, `1 - exp(π y I)` is the product of the signed factor `2 sin(π y / 2)`
and the unit-circle phase at `π y / 2 - π / 2`. -/
private lemma one_sub_exp_pi_mul_I_eq_polar (y : ℝ) :
    1 - Complex.exp (Real.pi * y * Complex.I) =
      (((2 * Real.sin (Real.pi * y / 2) : ℝ) : ℂ)) *
        (Real.cos (Real.pi * y / 2 - Real.pi / 2) +
          Real.sin (Real.pi * y / 2 - Real.pi / 2) * Complex.I) := by
  -- Specialize the general half-angle factorization to the `π y` phase used downstream.
  simpa [mul_assoc] using one_sub_exp_ofReal_mul_I_eq_polar (Real.pi * y)

/-- The principal argument of `1 - exp(π y I)` on `(0, 2)` is the
expected half-angle `π y / 2 - π / 2`. -/
private lemma arg_one_sub_exp_pi_mul_I {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    Complex.arg (1 - Complex.exp (Real.pi * y * Complex.I)) = Real.pi * y / 2 - Real.pi / 2 := by
  rw [one_sub_exp_pi_mul_I_eq_polar]
  -- The radius is positive and the angle already lies in the principal interval.
  simpa using
    Complex.arg_mul_cos_add_sin_mul_I (Real.two_sin_pi_mul_half_pos hy)
      (Real.pi_mul_half_sub_pi_div_two_mem_Ioc hy)

/-- For `y ∈ (0, 2)`, the ordered harmonic series at the phase
`q = exp(π y I)` converges to the negative principal logarithm of `1 - q`. -/
private lemma tendsto_exp_pi_mul_I_harmonic {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          Complex.exp (Real.pi * y * Complex.I) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      Filter.atTop
      (nhds (-Complex.log (1 - Complex.exp (Real.pi * y * Complex.I)))) := by
  apply Complex.tendsto_sum_range_pow_succ_div_succ
  · simpa only [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (Real.pi * y)
  · intro h
    have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one (Real.pi * y)
    rw [Complex.ofReal_mul, mul_comm Complex.I, h, sub_self, norm_zero,
      Real.norm_eq_abs, abs_of_pos (Real.two_sin_pi_mul_half_pos hy)] at hnorm
    exact (Real.two_sin_pi_mul_half_pos hy).ne' hnorm.symm

end Complex

namespace Real

/-- For `y ∈ (0, 2)`, the ordered sine partial sums with terms
`sin((n+1)πy) / ((n+1)π)` converge to the sawtooth value `(1 - y) / 2`. -/
public theorem tendsto_sawtooth_sine_partialSum {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        Finset.sum (Finset.range N) fun n ↦
          Real.sin ((n + 1 : ℝ) * Real.pi * y) / ((n + 1 : ℝ) * Real.pi))
      Filter.atTop (nhds ((1 - y) / 2)) := by
  let q : ℂ := Complex.exp (Real.pi * y * Complex.I)
  have hcomplex := Complex.tendsto_exp_pi_mul_I_harmonic hy
  have him :
      Filter.Tendsto
        (fun N : ℕ ↦
          Complex.im (∑ n ∈ Finset.range N, q ^ (n + 1) / ((n + 1 : ℕ) : ℂ)))
        Filter.atTop
        (nhds (Complex.im (-Complex.log (1 - q)))) := by
    have him0 : ContinuousAt (fun z : ℂ ↦ Complex.im z) (-Complex.log (1 - q)) :=
      Complex.continuous_im.continuousAt
    exact him0.tendsto.comp hcomplex
  have hscaled :
      Filter.Tendsto
        (fun N : ℕ ↦
          Complex.im (∑ n ∈ Finset.range N, q ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) / Real.pi)
        Filter.atTop
        (nhds (Complex.im (-Complex.log (1 - q)) / Real.pi)) := by
    exact him.div tendsto_const_nhds Real.pi_ne_zero
  have hrewrite :
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          Real.sin ((n + 1 : ℝ) * Real.pi * y) / ((n + 1 : ℝ) * Real.pi)) =
        (fun N : ℕ ↦
          Complex.im (∑ n ∈ Finset.range N, q ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) / Real.pi) := by
    funext N
    rw [sine_partialSum_eq_im_exp_harmonic]
    rw [Finset.sum_range_succ']
    simp [q]
  have hlimit :
      -(Complex.log (1 - q)).im / Real.pi = (1 - y) / 2 := by
    dsimp [q]
    rw [Complex.log_im, Complex.arg_one_sub_exp_pi_mul_I hy]
    calc
      -(Real.pi * y / 2 - Real.pi / 2) / Real.pi = (Real.pi * (1 - y) / 2) / Real.pi := by ring
      _ = (1 - y) / 2 := by field_simp [Real.pi_ne_zero]
  rw [hrewrite]
  simpa [Complex.neg_im, hlimit] using hscaled

end Real
