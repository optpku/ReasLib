/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Complex.CircleMean
public import ReasLib.Analysis.Complex.HarmonicMajorant
import ReasLib.MeasureTheory.Function.LpSeminorm.Power
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Harmonic measure on the disk

Integrate over the group of rotations. A single probability measure, depending
only on the relative position in the unit disk, works at every center and scale.
-/

public section

open InnerProductSpace MeasureTheory Metric

namespace Complex

variable {w : ℂ} (hw : ‖w‖ < 1)

include hw

theorem continuous_poissonKernel_toCircle :
    Continuous fun s : UnitAddCircle => poissonKernel 0 w s.toCircle := by
  simp only [poissonKernel_def, sub_zero]
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro s
  refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
  intro h
  exact hw.ne (h ▸ Circle.norm_coe _)

theorem poissonKernel_toCircle_nonneg (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w s.toCircle := by
  exact poissonKernel_nonneg_of_mem_sphere
    (R := 1) (by simp) (by simpa [mem_ball] using hw)

omit hw in
/-- The Poisson kernel relative to a radius vector depends only on its direction
relative to that vector and the fractional displacement. -/
theorem poissonKernel_add_mul (c w u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    poissonKernel c (c + w * z) (c + u * z) = poissonKernel 0 w u := by
  simp only [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel_def, add_sub_cancel_left, sub_zero, ← sub_mul, ← add_mul,
    mul_div_mul_right _ _ hz]

theorem integral_poissonKernel_toCircle :
    (∫ s : UnitAddCircle, poissonKernel 0 w s.toCircle) = 1 := by
  have h := (harmonicOnNhd_const (1 : ℝ)).circleAverage_poissonKernel_smul
    (show w ∈ ball 0 ‖(1 : ℂ)‖ by simpa [mem_ball] using hw)
  rw [Real.circleAverage_eq_integral_toCircle] at h
  simpa using h

/-- Harmonic measure for the unit disk, parametrized by rotations. -/
noncomputable def poissonMeasure (w : ℂ) : Measure UnitAddCircle :=
  volume.withDensity fun s => ENNReal.ofReal (poissonKernel 0 w s.toCircle)

theorem isProbabilityMeasure_poissonMeasure : IsProbabilityMeasure (poissonMeasure w) := by
  constructor
  rw [poissonMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_poissonKernel_toCircle hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall (poissonKernel_toCircle_nonneg hw)),
    integral_poissonKernel_toCircle hw, ENNReal.ofReal_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_poissonMeasure (g : UnitAddCircle → F) :
    (∫ s, g s ∂poissonMeasure w) =
      ∫ s : UnitAddCircle, poissonKernel 0 w s.toCircle • g s := by
  rw [poissonMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_poissonKernel_toCircle hw).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (poissonKernel_toCircle_nonneg hw _)]

end Complex

namespace InnerProductSpace.HarmonicOnNhd

open Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {f : ℂ → F} {c z w : ℂ}

omit [CompleteSpace F] in
theorem continuous_comp_toCircle (hf : HarmonicOnNhd f (closedBall c ‖z‖)) :
    Continuous fun s : UnitAddCircle => f (c + (s.toCircle : ℂ) * z) := by
  refine hf.continuousOn.comp_continuous (by fun_prop) ?_
  intro s
  simp [mem_closedBall, dist_eq_norm]

/-- Poisson representation of a Banach-valued harmonic map. The degenerate
circle is allowed, and the integration variable acts by rotations. -/
theorem integral_poissonMeasure (hf : HarmonicOnNhd f (closedBall c ‖z‖))
    (hw : ‖w‖ < 1) :
    (∫ s : UnitAddCircle, f (c + (s.toCircle : ℂ) * z) ∂poissonMeasure w) = f (c + w * z) := by
  let := isProbabilityMeasure_poissonMeasure hw
  by_cases hz : z = 0
  · simp [hz]
  have hcont := hf.continuous_comp_toCircle
  have hi : Integrable (fun s : UnitAddCircle =>
      poissonKernel 0 w s.toCircle • f (c + (s.toCircle : ℂ) * z)) :=
    ((continuous_poissonKernel_toCircle hw).smul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm : c + w * z ∈ ball c ‖z‖ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) hw
  rw [Complex.integral_poissonMeasure hw, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro L
  rw [← L.integral_comp_comm hi]
  have h := (hf.comp_CLM L).circleAverage_poissonKernel_smul hm
  rw [Real.circleAverage_eq_integral_toCircle] at h
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)) h
  change L (_ • _) = poissonKernel c (c + w * z) (c + (s.toCircle : ℂ) * z) • L _
  rw [map_smul, poissonKernel_add_mul _ _ _ hz]

/-- The squared norm is dominated by its Poisson average on every circle. -/
theorem norm_sq_le_integral_poissonMeasure (hf : HarmonicOnNhd f (closedBall c ‖z‖))
    (hw : ‖w‖ < 1) :
    ‖f (c + w * z)‖ ^ 2 ≤
      ∫ s : UnitAddCircle, ‖f (c + (s.toCircle : ℂ) * z)‖ ^ 2 ∂poissonMeasure w := by
  let := isProbabilityMeasure_poissonMeasure hw
  have hcont := hf.continuous_comp_toCircle
  have hi := (memLp_two_iff_integrable_sq_norm
    (hcont.aestronglyMeasurable (μ := poissonMeasure w))).mpr
    ((hcont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [hf.integral_poissonMeasure hw, probReal_univ, one_mul] using
    hi.norm_integral_sq_le_measure_mul_integral_norm_sq

end InnerProductSpace.HarmonicOnNhd
