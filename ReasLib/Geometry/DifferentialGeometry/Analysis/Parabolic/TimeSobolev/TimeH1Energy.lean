/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import ReasLib.Analysis.InnerProductSpace.Energy

open Filter Function Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace
open MeasureTheory

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

noncomputable section

namespace timeH1

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
variable {T : ℝ}

section Hilbert

variable [InnerProductSpace ℝ X]

theorem norm_sq_sub_norm_sq_eq_two_intervalIntegral
    (u : timeH1 X T) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ‖u.toFun b‖ ^ 2 - ‖u.toFun a‖ ^ 2 =
      ∫ t in a..b, 2 * inner ℝ (u.toFun t) (u.deriv t) := by
  have hT : 0 ≤ T := ha.1.trans ha.2
  have hu : AbsolutelyContinuousOnInterval u.toFun a b :=
    (u.absolutelyContinuousOnInterval_toFun hT).mono (by
      simpa only [uIcc_of_le hT] using uIcc_subset_Icc ha hb)
  exact (hu.integral_two_mul_inner_deriv (v := u.deriv)
    (u.ae_hasDerivAt_toFun.filter_mono
      (ae_mono (Measure.restrict_mono (uIcc_subset_Icc ha hb) le_rfl)))).symm

theorem norm_sq_sub_norm_sq_eq_two_inner (u : timeH1 X T) (hT : 0 ≤ T) :
    ‖u.toFun T‖ ^ 2 - ‖u.toFun 0‖ ^ 2 =
      2 * inner ℝ u.toFunL2 u.deriv := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  rw [u.norm_sq_sub_norm_sq_eq_two_intervalIntegral h0 hTmem,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_const_mul, TimeSobolev.inner_def]
  congr 1
  apply MeasureTheory.integral_congr_ae
  have hae := TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
  change _ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] _ at hae
  filter_upwards [hae] with t ht
  change inner ℝ (u.toFun t) (u.deriv t) =
    inner ℝ (TimeSobolev.ofContinuousOn u.continuousOn_toFun t) (u.deriv t)
  rw [ht]

/-- Exact energy balance on the whole time interval for L² data. -/
theorem norm_deriv_add_smul_sq (u : timeH1 X T) (hT : 0 ≤ T) (c : ℝ) :
    ‖u.deriv + c • u.toFunL2‖ ^ 2 = ‖u.deriv‖ ^ 2 + ‖c • u.toFunL2‖ ^ 2 +
      c * (‖u.toFun T‖ ^ 2 - ‖u.initial‖ ^ 2) := by
  have h := u.norm_sq_sub_norm_sq_eq_two_inner hT
  rw [toFun_zero] at h
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm u.toFunL2, h]
  ring

end Hilbert

end timeH1

end

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
