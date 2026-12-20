/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Complex.PoissonMeasure
import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
import ReasLib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ReasLib.MeasureTheory.Function.L2
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Mean square on disks

The Poisson representation writes a dilation as an average of rotations.
Consequently dilation contracts the weighted square integral for any
nonnegative radial weight. Changing variables gives sharp decay estimates
for harmonic maps and for holomorphic functions vanishing at the center.
-/

public section

open MeasureTheory Metric Set Complex InnerProductSpace

theorem Complex.measurePreserving_rotation_ball (u : Circle) (R : ℝ) :
    MeasurePreserving (fun z : ℂ => (u : ℂ) * z)
      (volume.restrict (ball 0 R)) (volume.restrict (ball 0 R)) := by
  have h := (rotation u).measurePreserving.restrict_preimage
    (isOpen_ball (x := (0 : ℂ)) (ε := R)).measurableSet
  rwa [LinearIsometryEquiv.preimage_ball, map_zero] at h

namespace InnerProductSpace.HarmonicOnNhd

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ℂ → F} {c : ℂ} {R r : ℝ}

private theorem measurable_rotation :
    Measurable (Function.uncurry (fun s : UnitAddCircle => fun z : ℂ => (s.toCircle : ℂ) * z)) :=
  (show Continuous (fun p : UnitAddCircle × ℂ => (p.1.toCircle : ℂ) * p.2) by fun_prop).measurable

/-- A mean value identity on the open disk, assuming only integrability there. -/
theorem integral_ball (hf : HarmonicOnNhd f (ball c R)) (hi : IntegrableOn f (ball c R)) :
    (∫ z in ball c R, f z) = volume.real (ball c R) • f c := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hi' : Integrable (fun z => f (c + z)) (volume.restrict (ball 0 R)) :=
    ((volume.measurePreserving_add_left_ball c R).integrable_comp hi.1).mpr hi
  rw [← setIntegral_const, ← volume.setIntegral_ball_add_left f,
    ← volume.setIntegral_ball_add_left (fun _ => f c)]
  refine hi'.integral_eq_of_average (ν := volume) measurable_rotation
    (Filter.Eventually.of_forall fun s => (measurePreserving_rotation_ball s.toCircle R).map_eq) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  rw [mem_ball, dist_zero_right] at hz
  exact (hf.mono (closedBall_subset_ball hz)).integral_toCircle le_rfl

/-- Dilation contracts the square integral with a fixed nonnegative radial
weight. Only the product at the original scale needs to be integrable. -/
theorem integral_radial_mul_norm_sq_le (hf : HarmonicOnNhd f (ball c R))
    {ρ : ℝ → ℝ} (hρ : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hi : IntegrableOn (fun z => ρ ‖z - c‖ * ‖f z‖ ^ 2) (ball c R))
    {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ z in ball 0 R, ρ ‖z‖ * ‖f (c + w * z)‖ ^ 2) ≤
      ∫ z in ball c R, ρ ‖z - c‖ * ‖f z‖ ^ 2 := by
  let := isProbabilityMeasure_poissonMeasure hw
  have hi' := ((volume.measurePreserving_add_left_ball c R).integrable_comp hi.1).mpr hi
  simp only [Function.comp_def, add_sub_cancel_left] at hi'
  rw [← volume.setIntegral_ball_add_left (fun z => ρ ‖z - c‖ * ‖f z‖ ^ 2)]
  simp only [add_sub_cancel_left]
  refine hi'.integral_le_of_le_average (ν := poissonMeasure w) measurable_rotation
    (Filter.Eventually.of_forall fun s => (measurePreserving_rotation_ball s.toCircle R).map_eq)
    (Filter.Eventually.of_forall fun z => mul_nonneg (hρ _ (norm_nonneg _)) (sq_nonneg _)) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  rw [mem_ball, dist_zero_right] at hz
  simp only [norm_mul, Circle.norm_coe, one_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((hf.mono (closedBall_subset_ball hz)).norm_sq_le_integral_poissonMeasure hw)
    (hρ _ (norm_nonneg _))

/-- A homogeneous radial weight contributes its degree to the decay exponent. -/
theorem integral_norm_pow_mul_norm_sq_le (hf : HarmonicOnNhd f (ball c R)) (n : ℕ)
    (hi : IntegrableOn (fun z => ‖z - c‖ ^ n * ‖f z‖ ^ 2) (ball c R))
    (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ z in ball c r, ‖z - c‖ ^ n * ‖f z‖ ^ 2) ≤
      (r / R) ^ (2 + n) * ∫ z in ball c R, ‖z - c‖ ^ n * ‖f z‖ ^ 2 := by
  rcases hr.eq_or_lt with h | hr
  · simp [← h, pow_add]
  rcases hrR.eq_or_lt with h | hrR
  · simp [← h, hr.ne']
  have ht := div_pos hr (hr.trans hrR)
  have ht' : ‖((r / R : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact (div_lt_one (hr.trans hrR)).mpr hrR
  have h := hf.integral_radial_mul_norm_sq_le (ρ := (· ^ n))
    (fun _ ha => pow_nonneg ha _) hi ht'
  have he := volume.setIntegral_ball_add_smul
    (fun z => ‖z - c‖ ^ n * ‖f z‖ ^ 2) c R ht
  simp only [Complex.finrank_real_complex, smul_eq_mul, div_mul_cancel₀ _ (hr.trans hrR).ne',
    add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_pow, mul_assoc,
    integral_const_mul, Complex.real_smul] at he
  rw [pow_add, mul_assoc, ← inv_mul_le_iff₀ (by positivity : 0 < (r / R) ^ 2), ← he]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)

/-- The mean square is nondecreasing with the radius. The constant is sharp
already on constant functions. -/
theorem integral_norm_sq_le_radius_ratio_sq (hf : HarmonicOnNhd f (ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball c R)) (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ z in ball c r, ‖f z‖ ^ 2) ≤ (r / R) ^ 2 * ∫ z in ball c R, ‖f z‖ ^ 2 := by
  simpa using hf.integral_norm_pow_mul_norm_sq_le 0 (by simpa using hi) hr hrR

end InnerProductSpace.HarmonicOnNhd

/-- The difference from the center vanishes to first order. Divide once by
the radius vector and use the harmonic estimate with the weight of degree two. -/
theorem AnalyticOnNhd.integral_norm_sub_center_sq_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {c : ℂ} {r R : ℝ} (hf : AnalyticOnNhd ℂ f (ball c R))
    (hi : IntegrableOn (fun z => ‖f z - f c‖ ^ 2) (ball c R)) (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ z in ball c r, ‖f z - f c‖ ^ 2) ≤ (r / R) ^ 4 * ∫ z in ball c R, ‖f z - f c‖ ^ 2 := by
  rcases (hr.trans hrR).eq_or_lt with h | h
  · simp [← h, le_antisymm (hrR.trans h.ge) hr]
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds c h)).mpr hf.differentiableOn
  have hh : HarmonicOnNhd (dslope f c) (ball c R) :=
    fun z hz => (hd.analyticOnNhd isOpen_ball z hz).harmonicAt
  have he (z : ℂ) : ‖z - c‖ ^ 2 * ‖dslope f c z‖ ^ 2 = ‖f z - f c‖ ^ 2 := by
    rw [← mul_pow, ← norm_smul, sub_smul_dslope]
  simpa only [he] using hh.integral_norm_pow_mul_norm_sq_le 2 (by simpa only [he] using hi) hr hrR

/-- Oscillation of a holomorphic map bounded by its total energy on the outer
disk. The coefficient is attained by linear maps vanishing at the center. -/
theorem AnalyticOnNhd.integral_norm_sub_center_sq_le_integral_norm_sq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} {c : ℂ} {r R : ℝ} (hf : AnalyticOnNhd ℂ f (ball c R))
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball c R)) (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ z in ball c r, ‖f z - f c‖ ^ 2) ≤ (r / R) ^ 4 * ∫ z in ball c R, ‖f z‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ F
  let μ := (volume : Measure ℂ).restrict (ball c R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hl : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm
    (hf.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr hi
  have hs : MemLp (fun z => f z - f c) 2 μ := hl.sub (memLp_const _)
  have hi' := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
  refine (hf.integral_norm_sub_center_sq_le hi' hr hrR).trans (mul_le_mul_of_nonneg_left ?_
    (by positivity))
  have hh : HarmonicOnNhd f (ball c R) := fun z hz => (hf z hz).harmonicAt
  have hm : ∫ z, f z ∂μ = μ.real univ • f c := by
    simpa only [μ, Measure.real, Measure.restrict_apply_univ] using
      hh.integral_ball (hl.integrable (by norm_num))
  exact (hl.integral_norm_sub_sq_of_integral_eq_smul hm).trans_le (sub_le_self _ (by positivity))
