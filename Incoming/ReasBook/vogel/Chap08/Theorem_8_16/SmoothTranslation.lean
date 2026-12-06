/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Sobolev.Translation

/-!
# Smooth translation estimate

This module records the whole-space L¹ translation estimate used in the
mollification argument for BV compactness.
-/

public section

open MeasureTheory

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.SmoothTranslation -/
#check (_root_.ContDiff.integral_norm_translate_sub_le :
  ∀ {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ},
    ContDiff ℝ 1 g → HasCompactSupport g → ∀ (a : EuclideanSpace ℝ (Fin d)),
    (∫ x, ‖g (x + a) - g x‖) ≤ (∫ x, ‖fderiv ℝ g x‖) * ‖a‖)

namespace VariationalRegularization.BVCompactness

/-- The L¹ displacement under translation of a compactly supported C¹ function is
bounded by the translation length times the integral of the derivative operator norm. -/
lemma smooth_integral_norm_translate_sub_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (a : EuclideanSpace ℝ (Fin d)) :
    (∫ x, ‖g (x + a) - g x‖) ≤ (∫ x, ‖fderiv ℝ g x‖) * ‖a‖ :=
  ContDiff.integral_norm_translate_sub_le hg hc a

end VariationalRegularization.BVCompactness
