/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Penghao Yu, Zhipeng Cao, Zaiwen Wen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
namespace OptlibRecovery.GradientDiv
variable (a b c d : ℝ)
lemma Vert_abs : ‖|a|-|b|‖ ≤ ‖a-b‖ := by
  simpa only [Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub a b
lemma Vert_div : ‖a/b‖ = ‖a‖ * ‖1/b‖ := by
  simp [div_eq_mul_inv, norm_mul]
lemma Simplifying₁ (h₁ : a ≠ 0) (h₂ : b ≠ 0) (h₃ : ‖b‖/2 ≤ ‖a‖) :
    ‖1/(b*b*a)‖ ≤ ‖2/(b*b*b)‖ := by
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr h₂
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr h₁
  have hden : ‖b‖*‖b‖*‖b‖/2 ≤ ‖b‖*‖b‖*‖a‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h₃ (mul_nonneg (norm_nonneg b) (norm_nonneg b))]
  have hi := one_div_le_one_div_of_le (by positivity : 0 < ‖b‖*‖b‖*‖b‖/2) hden
  have htwo : ‖(2 : ℝ)‖ = 2 := by norm_num
  simpa only [norm_div, norm_one, norm_mul, htwo, one_div_div] using hi
lemma Simplifying₂ (h₁ : a ≠ 0) (h₂ : 0 ≤ c) :
    ‖2/(a*a*a)‖*b*(c+1)*(d*‖a‖*‖a‖*‖a‖/(4*(c+1))) = (d/2)*b := by
  have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h₁
  have hc : c+1 ≠ 0 := by linarith
  have htwo : ‖(2 : ℝ)‖ = 2 := by norm_num
  simp only [norm_div, norm_mul, htwo]
  field_simp [ha, hc]
  ring
lemma div_div_mul (h₁ : a/b ≤ c) (h₂ : 0 < a) (h₃ : 0 < b) (h₄ : 0 < c) :
    1/c ≤ b/a := by
  simpa only [one_div_div] using one_div_le_one_div_of_le (div_pos h₂ h₃) h₁
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [hcomplete : CompleteSpace E]
variable {f : E → ℝ} {x grad : E}
include hcomplete in
 theorem HasGradientAt.one_div (hf : HasGradientAt f grad x) (h₁ : ¬ f x = (0 : ℝ)) :
    HasGradientAt (fun y => (1 : ℝ)/f y) (-((1 : ℝ)/(f x)^2) • grad) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [Function.comp_def, map_smul] using
    (hasDerivAt_inv h₁).comp_hasFDerivAt x hf.hasFDerivAt
end OptlibRecovery.GradientDiv
