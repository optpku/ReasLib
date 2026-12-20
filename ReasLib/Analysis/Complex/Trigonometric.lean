/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Complex trigonometric functions and vertical growth

De Moivre's formula holds for complex arguments and every integer power.
Writing `cos z + sin z * I` as `exp (z * I)` reduces the identity
to the exponential law for integer multiples, including negative powers.
-/

@[expose] public section

theorem Real.cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]

theorem Real.exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) zero_le_two

namespace Complex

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

end Complex
