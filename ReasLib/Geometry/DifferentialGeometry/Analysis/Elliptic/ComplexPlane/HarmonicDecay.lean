/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Complex.HarmonicEnergy
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ComplexPlane.HarmonicMeanValue
import ReasLib.Analysis.Complex.CauchyEstimate
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem harmonic_integral_norm_sq_le_radius_ratio_sq
    {f : ℂ → F} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hf : HarmonicOnNhd f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R)) :
    (∫ z in Metric.ball c r, ‖f z‖ ^ 2) ≤
      16 * (r / R) ^ 2 * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  rw [mul_assoc]
  exact (hf.integral_norm_sq_le_radius_ratio_sq hi hr (by linarith)).trans
    (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (by norm_num))

theorem holomorphic_norm_deriv_sq_le_disk_energy
    {f : ℂ → ℂ} {c x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R))
    (hx : x ∈ Metric.ball c (R / 4)) :
    ‖deriv f x‖ ^ 2 ≤ (64 / (Real.pi * R ^ 4)) * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  let E := ∫ z in Metric.ball c R, ‖f z‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  let C := Real.sqrt ((4 / (Real.pi * R ^ 2)) * E)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCeq : C ^ 2 = (4 / (Real.pi * R ^ 2)) * E := Real.sq_sqrt (by positivity)
  have hball : Metric.closedBall x (R / 4) ⊆ Metric.ball c (R / 2) :=
    Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.mp hx])
  have hnorm (y : ℂ) (hy : y ∈ Metric.ball c (R / 2)) : ‖f y‖ ≤ C := by
    have hsub : Metric.closedBall y (R / 2) ⊆ Metric.ball c R :=
      Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.mp hy])
    have hm := harmonic_norm_sq_le_disk_average (half_pos hR)
      (fun z hz => (hf z (hsub hz)).harmonicAt)
    have hmono : (∫ z in Metric.closedBall y (R / 2), ‖f z‖ ^ 2) ≤ E :=
      setIntegral_mono_set hi (Eventually.of_forall fun z => sq_nonneg _)
        (Eventually.of_forall hsub)
    have hratio : 1 / (Real.pi * (R / 2) ^ 2) = 4 / (Real.pi * R ^ 2) := by ring
    rw [hratio] at hm
    have hh := hm.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    exact (sq_le_sq₀ (norm_nonneg _) hC).mp (hh.trans_eq hCeq.symm)
  have hd := (hf.mono (Metric.ball_subset_ball (by linarith : R / 2 ≤ R))).differentiableOn
    |>.norm_deriv_le_of_closedBall_subset (by positivity : 0 < R / 4) hball hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [div_pow, hCeq] at hsq
  have heq : ((4 / (Real.pi * R ^ 2)) * E) / (R / 4) ^ 2 =
      (64 / (Real.pi * R ^ 4)) * E := by ring
  exact hsq.trans_eq heq

theorem holomorphic_norm_deriv_sq_le_integral_norm_sq
    {f : ℂ → ℂ} {c x : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R))
    (hx : x ∈ Metric.ball c (R / 4)) :
    ‖deriv f x‖ ^ 2 ≤ (256 / (Real.pi * R ^ 4)) * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  exact (holomorphic_norm_deriv_sq_le_disk_energy hR hf hi hx).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (integral_nonneg fun _ => sq_nonneg _))

theorem holomorphic_integral_sub_center_sq_le_radius_ratio_pow_four
    {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (Metric.ball c R)) :
    (∫ z in Metric.ball c r, ‖f z - f c‖ ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ z in Metric.ball c R, ‖f z‖ ^ 2 := by
  rw [mul_assoc]
  exact (hf.integral_norm_sub_center_sq_le_integral_norm_sq hi hr (by linarith)).trans
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (by norm_num))

/-- Both gradient estimates follow by taking the complex derivative and
subtracting the same arbitrary constant. -/
theorem harmonic_integral_derivative_decay
    {f : ℂ → ℝ} {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hf : HarmonicOnNhd f (Metric.ball c R)) (a b : ℝ)
    (hi : IntegrableOn (fun z => (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2)
      (Metric.ball c R)) :
    (∫ z in Metric.ball c r, (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2) ≤
        (r / R) ^ 2 * ∫ z in Metric.ball c R,
          (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2 ∧
    (∫ z in Metric.ball c r,
      (fderiv ℝ f z 1 - fderiv ℝ f c 1) ^ 2 +
        (fderiv ℝ f z Complex.I - fderiv ℝ f c Complex.I) ^ 2) ≤
      (r / R) ^ 4 * ∫ z in Metric.ball c R,
        (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2 := by
  let g : ℂ → ℂ := fun z => (fderiv ℝ f z 1 - a) - Complex.I * (fderiv ℝ f z Complex.I - b)
  have hg : AnalyticOnNhd ℂ g (Metric.ball c R) := by
    have heq : g = (fun z => (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) -
        (a - Complex.I * b)) := by funext z; dsimp only [g]; ring
    rw [heq]
    exact fun z hz => (HarmonicAt.analyticAt_complex_partial (hf z hz)).sub analyticAt_const
  have heq (z : ℂ) : ‖g z‖ ^ 2 = (fderiv ℝ f z 1 - a) ^ 2 +
      (fderiv ℝ f z Complex.I - b) ^ 2 := by
    rw [Complex.sq_norm]
    simp [g, Complex.normSq_apply]
    ring
  have hdiff (z : ℂ) : ‖g z - g c‖ ^ 2 =
      (fderiv ℝ f z 1 - fderiv ℝ f c 1) ^ 2 +
        (fderiv ℝ f z Complex.I - fderiv ℝ f c Complex.I) ^ 2 := by
    rw [Complex.sq_norm]
    simp [g, Complex.normSq_apply]
    ring
  have hgi : IntegrableOn (fun z => ‖g z‖ ^ 2) (Metric.ball c R) := by simpa only [heq] using hi
  have hh : HarmonicOnNhd g (Metric.ball c R) := fun z hz => (hg z hz).harmonicAt
  simpa only [heq, hdiff] using And.intro (hh.integral_norm_sq_le_radius_ratio_sq hgi hr hrR)
    (hg.integral_norm_sub_center_sq_le_integral_norm_sq hgi hr hrR)

theorem harmonic_integral_derivative_sq_le_radius_ratio_sq
    {f : ℂ → ℝ} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 2)
    (hf : HarmonicOnNhd f (Metric.ball c R))
    (hi : IntegrableOn (fun z => (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2)
      (Metric.ball c R)) :
    (∫ z in Metric.ball c r, (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2) ≤
      16 * (r / R) ^ 2 * ∫ z in Metric.ball c R,
        (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 := by
  have h := (harmonic_integral_derivative_decay hr (by linarith : r ≤ R) hf 0 0
    (by simpa only [sub_zero] using hi)).1
  simp only [sub_zero] at h
  rw [mul_assoc]
  exact h.trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))

theorem harmonic_integral_derivative_sub_center_sq_le_radius_ratio_pow_four
    {f : ℂ → ℝ} {c : ℂ} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hf : HarmonicOnNhd f (Metric.ball c R)) (a b : ℝ)
    (hi : IntegrableOn (fun z => (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2)
      (Metric.ball c R)) :
    (∫ z in Metric.ball c r,
      (fderiv ℝ f z 1 - fderiv ℝ f c 1) ^ 2 +
        (fderiv ℝ f z Complex.I - fderiv ℝ f c Complex.I) ^ 2) ≤
      256 * (r / R) ^ 4 * ∫ z in Metric.ball c R,
        (fderiv ℝ f z 1 - a) ^ 2 + (fderiv ℝ f z Complex.I - b) ^ 2 := by
  rw [mul_assoc]
  exact (harmonic_integral_derivative_decay hr (by linarith : r ≤ R) hf a b hi).2.trans
    (le_mul_of_one_le_left (mul_nonneg (by positivity)
      (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))

end DifferentialGeometry.Analysis

end
