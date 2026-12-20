/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.GaussianMeasure
import ReasLib.MeasureTheory.Integral.Lipschitz

/-!
# Lipschitz functions under the standard product Gaussian

Real-valued Lipschitz functions on a finite real product are integrable under the standard
product Gaussian. Subtracting their Gaussian expectation gives centered functions of mean zero.
-/

open MeasureTheory

namespace LipschitzConcentration

variable {n : ℕ}

/-- A Lipschitz function on a finite real product has at most linear growth in the
supremum norm, with offset `|f 0|`. -/
lemma lipschitz_linear_growth (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) (w : Fin n → ℝ) :
    |f w| ≤ |f 0| + L * ‖w‖ := by
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal L hL, dist_zero_right]
    using hf.norm_le_add_mul_dist 0 w

/-- A real-valued Lipschitz function on a finite real product is integrable under
the standard product Gaussian measure. -/
lemma lipschitz_integrable_stdGaussianPi (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    Integrable f (GaussianMeasure.stdGaussianPi n) := by
  rw [Real.toNNReal_of_nonneg hL] at hf
  exact hf.integrable_of_integrable_dist 0
    (by simpa only [dist_zero_right] using GaussianMeasure.norm_integrable_stdGaussianPi (n := n))

/-- Center a real-valued function `f` by subtracting its expectation under the standard
product Gaussian. -/
noncomputable def centeredLipschitz (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun w => f w - ∫ w', f w' ∂(GaussianMeasure.stdGaussianPi n)

/-- A real-valued Lipschitz function centered by its standard product Gaussian expectation
has mean zero under the same measure. -/
lemma integral_centeredLipschitz_eq_zero (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) :
    ∫ w, centeredLipschitz f w ∂(GaussianMeasure.stdGaussianPi n) = 0 := by
  unfold centeredLipschitz
  rw [integral_sub (lipschitz_integrable_stdGaussianPi f L hL hf) (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

end LipschitzConcentration
