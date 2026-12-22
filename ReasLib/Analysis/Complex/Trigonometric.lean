/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Complex trigonometric functions and vertical growth

De Moivre's formula holds for complex arguments and every integer power.
Writing `cos z + sin z * I` as `exp (z * I)` reduces the identity
to the exponential law for integer multiples, including negative powers.
The zeros of the hyperbolic sine and cosine lie on the imaginary axis, and the
hyperbolic tangent has period `π * I`.
-/

@[expose] public section

theorem Real.cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

theorem Real.exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) zero_le_two

namespace Complex

open scoped Real

lemma sinh_zero_iff (ζ : ℂ) : sinh ζ = 0 ↔ (∃ k : ℤ, ζ = k * π * I) := by
  rw [← mul_left_inj' I_ne_zero, ← Complex.sin_mul_I, zero_mul, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; use -k; apply (mul_left_inj' I_ne_zero).mp; rw [hk]; ring_nf; simp; ring
  · rintro ⟨k, hk⟩; use -k; rw [hk]; ring_nf; simp; ring

lemma cosh_zero_iff (ζ : ℂ) : Complex.cosh ζ = 0 ↔ (∃ k : ℤ, ζ = ((k : ℂ) + 1 / 2) * π * I) := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    use -k - 1
    apply (mul_left_inj' I_ne_zero).mp
    rw [hk]
    field_simp [I_sq]
    simp; ring
  · rintro ⟨k, hk⟩
    use -k - 1
    rw [hk]
    field_simp [I_sq]
    simp; ring

lemma sinh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.sinh z ≠ 0 := by
  rw [ne_eq, sinh_zero_iff]
  rintro ⟨k, hk⟩
  apply hz
  simpa using congr_arg Complex.re hk

lemma sinh_ne_zero_of_im {z : ℂ} (hz : ∀ k : ℤ, z.im ≠ (k : ℝ) * π) : Complex.sinh z ≠ 0 := by
  rw [ne_eq, sinh_zero_iff]
  rintro ⟨k, hk⟩
  apply hz k
  simpa using congr_arg Complex.im hk

lemma cosh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.cosh z ≠ 0 := by
  rw [ne_eq, cosh_zero_iff]
  rintro ⟨k, hk⟩
  apply hz
  simpa using congr_arg Complex.re hk

theorem tanh_add_int_mul_pi_I (z : ℂ) (m : ℤ) : tanh (z + π * I * m) = tanh z := by
  simpa [zsmul_eq_mul, mul_comm (m : ℂ)] using tanh_periodic.zsmul m z

/-- The integer power of cos z + i sin z is cos (nz) + i sin (nz). -/
theorem cos_add_sin_mul_I_zpow (n : ℤ) (z : ℂ) :
    (cos z + sin z * I) ^ n = cos ((n : ℂ) * z) + sin ((n : ℂ) * z) * I := by
  rw [← exp_mul_I, ← exp_mul_I, ← exp_int_mul, mul_assoc]

theorem norm_sinh_sq (z : ℂ) :
    ‖sinh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  conv_lhs => rw [← re_add_im z, sinh_add, sinh_mul_I, cosh_mul_I, Complex.sq_norm, normSq_apply]
  simp only [← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos,
    add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring_nf
  rw [Real.cos_sq', Real.cosh_sq']
  ring

theorem norm_cosh_sq (z : ℂ) :
    ‖cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  conv_lhs => rw [← re_add_im z, cosh_add, sinh_mul_I, cosh_mul_I, Complex.sq_norm, normSq_apply]
  simp only [← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos,
    add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring_nf
  rw [Real.cos_sq', Real.cosh_sq']
  ring

theorem norm_sin_sq (z : ℂ) :
    ‖sin z‖ ^ 2 = Real.sinh z.im ^ 2 + Real.sin z.re ^ 2 := by
  simpa [sinh_mul_I, Complex.norm_mul] using norm_sinh_sq (z * I)

theorem norm_cos_sq (z : ℂ) :
    ‖cos z‖ ^ 2 = Real.sinh z.im ^ 2 + Real.cos z.re ^ 2 := by
  simpa [cosh_mul_I] using norm_cosh_sq (z * I)

theorem norm_cos_le_cosh (z : ℂ) : ‖cos z‖ ≤ Real.cosh z.im := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le, norm_cos_sq, Real.cosh_sq]
  exact add_le_add_right (Real.cos_sq_le_one _) _

theorem norm_sin_le_cosh (z : ℂ) : ‖sin z‖ ≤ Real.cosh z.im := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le, norm_sin_sq, Real.cosh_sq]
  exact add_le_add_right (Real.sin_sq_le_one _) _

theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| :=
  (norm_cos_le_cosh z).trans (Real.cosh_le_exp_abs _)

theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| :=
  (norm_sin_le_cosh z).trans (Real.cosh_le_exp_abs _)

/-- Real and imaginary parts of `sinh (2 * z) / 2 - z`. -/
lemma sinh_two_mul_div_two_sub_z (z : ℂ) :
    Complex.sinh (2 * z) / 2 - z =
    ↑(Real.sinh (2 * z.re) / 2 * Real.cos (2 * z.im) - z.re) +
    ↑(Real.cosh (2 * z.re) / 2 * Real.sin (2 * z.im) - z.im) * Complex.I := by
  rw [show 2 * z = ↑(2 * z.re) + ↑(2 * z.im) * Complex.I by apply Complex.ext <;> simp,
      Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  norm_cast
  apply Complex.ext <;> simp <;> ring

end Complex
