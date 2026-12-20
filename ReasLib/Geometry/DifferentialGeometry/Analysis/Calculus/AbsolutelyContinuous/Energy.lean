/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem norm_sub_le_integral_norm_deriv_of_absolutelyContinuousOnInterval
    {f : ℝ → E} {a b x y : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ ∫ t in a..b, ‖deriv f t‖ := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hordered {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      ‖f v - f u‖ ≤ ∫ t in a..b, ‖deriv f t‖ := by
    have hfuv : AbsolutelyContinuousOnInterval f u v := hf.mono (by
      rw [uIcc_of_le huv, uIcc_of_le hab]
      exact Icc_subset_Icc hu.1 hv.2)
    calc
      ‖f v - f u‖ = ‖∫ t in u..v, deriv f t‖ := by
        rw [hfuv.integral_deriv_eq_sub_vector]
      _ ≤ ∫ t in u..v, ‖deriv f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm huv
      _ ≤ ∫ t in a..b, ‖deriv f t‖ :=
        intervalIntegral.integral_mono_interval hu.1 huv hv.2
          (Filter.Eventually.of_forall fun t => norm_nonneg (deriv f t))
          hf.intervalIntegrable_deriv_vector.norm
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev]
    exact hordered hx hy hxy
  · exact hordered hy hx hyx

theorem norm_sub_sq_le_mul_integral_norm_deriv_sq_of_absolutelyContinuousOnInterval
    {f : ℝ → E} {a b x y : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Icc a b)))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ^ 2 ≤ (b - a) * (∫ t in a..b, ‖deriv f t‖ ^ 2) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hdisp := norm_sub_le_integral_norm_deriv_of_absolutelyContinuousOnInterval hf hx hy
  have hcs := hderiv.norm.integral_sq_le_measure_mul_integral_sq
  have hmeasure : (volume.restrict (Icc a b)).real univ = b - a := by
    rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hmeasure] at hcs
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hdisp ⊢
  exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun t => norm_nonneg (deriv f t))).2
    hdisp).trans hcs

end DifferentialGeometry.Analysis

end
