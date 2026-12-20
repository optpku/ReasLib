/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.Holder.Weighted

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators MeasureTheory

namespace DifferentialGeometry.Integral

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

alias holder_integral_prod_rpow_le_prod_integral_rpow := MeasureTheory.Holder.holder_integral_prod_rpow_le_prod_integral_rpow
alias holder_integral_mul_rpow_le := MeasureTheory.Holder.holder_integral_mul_rpow_le
alias integral_rpow_le_interpolation := MeasureTheory.Holder.integral_rpow_le_interpolation
alias integral_rpow_root_le_interpolation := MeasureTheory.Holder.integral_rpow_root_le_interpolation
alias integrable_rpow_of_integrable_rpow := MeasureTheory.Holder.integrable_rpow_of_integrable_rpow
alias integral_rpow_le_integral_rpow_mul_measure := MeasureTheory.Holder.integral_rpow_le_integral_rpow_mul_measure
alias integral_rpow_root_mono_of_measure_le_one := MeasureTheory.Holder.integral_rpow_root_mono_of_measure_le_one

private theorem critical_sobolev_rpow_factorization
    {d a : ℝ} (hd : 2 < d) :
    (a ^ 2) ^ (2 / d) *
        (|a| ^ (2 * d / (d - 2))) ^ (1 - 2 / d) =
      |a| ^ (2 + 4 / d) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hdpos : 0 < d := by linarith
  have hd0 : d ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  have htwo_div : 0 ≤ (2 : ℝ) / d := div_nonneg (by norm_num) hdpos.le
  have htheta : 0 ≤ 1 - (2 : ℝ) / d :=
    sub_nonneg.mpr ((div_le_one hdpos).2 (by linarith))
  have hcritical : 0 ≤ (2 : ℝ) * d / (d - 2) :=
    div_nonneg (mul_nonneg (by norm_num) hdpos.le) (by linarith)
  rw [show a ^ 2 = |a| ^ 2 by exact (sq_abs a).symm]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul ha, ← Real.rpow_mul ha]
  norm_num
  rw [← Real.rpow_add_of_nonneg ha (mul_nonneg (by norm_num) htwo_div)
    (mul_nonneg hcritical htheta)]
  congr 1
  field_simp
  ring

theorem critical_sobolev_interpolation
    {u : α → ℝ} {d : ℝ} (hd : 2 < d)
    (hu_meas : AEStronglyMeasurable u μ)
    (h2 : Integrable (fun x => u x ^ 2) μ)
    (hq : Integrable (fun x => |u x| ^ (2 * d / (d - 2))) μ) :
    ∫ x, |u x| ^ (2 + 4 / d) ∂μ ≤
      (∫ x, u x ^ 2 ∂μ) ^ (2 / d) *
        lpNorm u (ENNReal.ofReal (2 * d / (d - 2))) μ ^ 2 := by
  have hdpos : 0 < d := by linarith
  have hd2pos : 0 < d - 2 := by linarith
  have htheta : 0 ≤ (2 : ℝ) / d := div_nonneg (by norm_num) hdpos.le
  have htheta_one : (2 : ℝ) / d ≤ 1 := (div_le_one hdpos).2 (by linarith)
  have hholder := holder_integral_mul_rpow_le
    h2 hq (ae_of_all μ fun x => sq_nonneg (u x))
    (ae_of_all μ fun x => Real.rpow_nonneg (abs_nonneg _) _)
    htheta htheta_one
  have hlhs :
      (∫ x, (u x ^ 2) ^ (2 / d) *
          (|u x| ^ (2 * d / (d - 2))) ^ (1 - 2 / d) ∂μ) =
        ∫ x, |u x| ^ (2 + 4 / d) ∂μ := by
    exact integral_congr_ae
      (ae_of_all μ fun x => critical_sobolev_rpow_factorization hd)
  rw [hlhs] at hholder
  have hqpos : 0 < 2 * d / (d - 2) :=
    div_pos (mul_pos (by norm_num) hdpos) hd2pos
  have hlp := lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal (2 * d / (d - 2)))
    (ENNReal.ofReal_ne_zero_iff.mpr hqpos)
    ENNReal.ofReal_ne_top hu_meas
  rw [ENNReal.toReal_ofReal hqpos.le] at hlp
  have habs : (fun x => ‖u x‖ ^ (2 * d / (d - 2))) =
      (fun x => |u x| ^ (2 * d / (d - 2))) := by
    funext x
    rw [Real.norm_eq_abs]
  rw [habs] at hlp
  have hA : 0 ≤ ∫ x, |u x| ^ (2 * d / (d - 2)) ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hnorm : lpNorm u (ENNReal.ofReal (2 * d / (d - 2))) μ ^ 2 =
      (∫ x, |u x| ^ (2 * d / (d - 2)) ∂μ) ^ (1 - 2 / d) := by
    rw [hlp]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hA]
    congr 1
    norm_num
    field_simp
  rw [← hnorm] at hholder
  exact hholder

end DifferentialGeometry.Integral

end
