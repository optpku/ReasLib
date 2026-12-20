/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.CoefficientOperator
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Rescaling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import ReasLib.MeasureTheory.Measure.Haar.Average
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare.Convex

noncomputable section

open MeasureTheory Filter Set DeGiorgi
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_poincare_constant
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ}, MemW01p 2 f Ω →
      ∀ hw : MemW1pWitness 2 f Ω,
        ‖hw.memLp.toLp f‖ ≤ C * ‖gradLpOfWitness hw‖ := by
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨Metric.diam Ω, Metric.diam_nonneg, fun {f} hf hw => ?_⟩
  have h := hf.eLpNorm_le_diam_mul hΩ hΩ_bdd (by norm_num) (by simp) hw
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.weakGrad_memLp.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Metric.diam_nonneg] at hr
  simpa only [gradLpOfWitness, Lp.norm_toLp] using hr

local notation "B" => Metric.ball (0 : E) 1

/-- Using Hilbert variance before passing to the smooth approximation limit
saves a factor two and avoids squaring the line integral factor. -/
theorem integral_sub_average_sq_le_CPoincVal_mul_weakGrad
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u B) :
    (∫ x in B, (u x - ⨍ y in B, u y) ^ 2) ≤
      CPoincVal d * ∫ x in B, ‖hu.weakGrad x‖ ^ 2 := by
  have h := integral_sub_average_sq_le_lineMapFactor measurableSet_ball (convex_ball _ _)
    Set.Subset.rfl hu (D := 2) fun x hx y hy => by
      simpa only [dist_eq_norm, mul_one] using
        (Metric.mem_ball.mp (Metric.ball_subset_ball_two_mul_of_mem hy hx)).le
  rw [show lineMapIntegralFactor d / 2 * 2 ^ 2 = CPoincVal d by unfold CPoincVal; ring] at h
  exact h

private theorem CPoincVal_le_sq (d : ℕ) : CPoincVal d ≤ (CPoincVal d) ^ 2 := by
  exact le_self_pow₀ (one_le_CPoincVal d) (by decide)

theorem integral_sub_average_sq_le_weakGrad
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u B) :
    (∫ x in B, (u x - ⨍ y in B, u y) ^ 2) ≤
      (DeGiorgi.CPoincVal d) ^ 2 * ∫ x in B, ‖hu.weakGrad x‖ ^ 2 := by
  exact (integral_sub_average_sq_le_CPoincVal_mul_weakGrad hu).trans
    (mul_le_mul_of_nonneg_right (CPoincVal_le_sq d) (by positivity))

theorem integral_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad
    {u : E → ℝ} {c : E} {R : ℝ} (hR : 0 < R)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R)) :
    (∫ x in Metric.ball c R, (u x - ⨍ y in Metric.ball c R, u y) ^ 2) ≤
      CPoincVal d * R ^ 2 *
        ∫ x in Metric.ball c R, ‖hu.weakGrad x‖ ^ 2 := by
  have hp := integral_sub_average_sq_le_CPoincVal_mul_weakGrad (hu.rescaleToUnitBall hR)
  rw [Measure.setAverage_ball_add_smul volume u c one_pos hR, mul_one] at hp
  have scale (f : E → ℝ) :
      (∫ z in B, f (c + R • z)) = (R ^ d)⁻¹ * ∫ x in Metric.ball c R, f x := by
    simpa only [mul_one, finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.setIntegral_ball_add_smul volume f c 1 hR
  rw [scale (fun x => (u x - ⨍ y in Metric.ball c R, u y) ^ 2)] at hp
  have hgrad : (∫ z in B, ‖(hu.rescaleToUnitBall hR).weakGrad z‖ ^ 2) =
      R ^ 2 * ((R ^ d)⁻¹ * ∫ x in Metric.ball c R, ‖hu.weakGrad x‖ ^ 2) := by
    change (∫ z in B, ‖R • hu.weakGrad (c + R • z)‖ ^ 2) = _
    simp_rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    rw [integral_const_mul, scale (fun x => ‖hu.weakGrad x‖ ^ 2)]
  rw [hgrad] at hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R ^ d)⁻¹)
  exact hp.trans_eq (by ring)

theorem integral_norm_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad
    {ι : Type*} [Fintype ι]
    {u : E → EuclideanSpace ℝ ι} {c : E} {R : ℝ} (hR : 0 < R)
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball c R)) :
    (∫ x in Metric.ball c R, ‖u x - ⨍ y in Metric.ball c R, u y‖ ^ 2) ≤
      CPoincVal d * R ^ 2 *
        ∑ i, ∫ x in Metric.ball c R, ‖(hu i).weakGrad x‖ ^ 2 := by
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm : MemLp u 2 (volume.restrict (Metric.ball c R)) :=
    MemLp.of_eval_piLp fun i => (hu i).memLp
  rw [hm.integral_norm_sub_average_sq_euclidean, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    integral_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad hR (hu i)

theorem integral_sub_average_sq_le_radius_sq_mul_weakGrad
    {u : E → ℝ} {c : E} {R : ℝ} (hR : 0 < R)
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball c R)) :
    (∫ x in Metric.ball c R, (u x - ⨍ y in Metric.ball c R, u y) ^ 2) ≤
      (DeGiorgi.CPoincVal d) ^ 2 * R ^ 2 *
        ∫ x in Metric.ball c R, ‖hu.weakGrad x‖ ^ 2 := by
  refine (integral_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad hR hu).trans ?_
  gcongr
  exact CPoincVal_le_sq d

theorem integral_norm_sub_average_sq_le_radius_sq_mul_weakGrad
    {ι : Type*} [Fintype ι]
    {u : E → EuclideanSpace ℝ ι} {c : E} {R : ℝ} (hR : 0 < R)
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball c R)) :
    (∫ x in Metric.ball c R, ‖u x - ⨍ y in Metric.ball c R, u y‖ ^ 2) ≤
      (DeGiorgi.CPoincVal d) ^ 2 * R ^ 2 *
        ∑ i, ∫ x in Metric.ball c R, ‖(hu i).weakGrad x‖ ^ 2 := by
  refine (integral_norm_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad hR hu).trans ?_
  gcongr
  exact CPoincVal_le_sq d

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
