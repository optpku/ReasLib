/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ReasLib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import ReasLib.MeasureTheory.Function.LpSeminorm.Power

/-!
# Circle means and rotational averaging

Haar measure on the additive circle of period one gives the usual circle
average in the plane. Invariance of Lebesgue measure under rotations then
turns the harmonic mean value property into a radial convolution identity.
-/

public section

open MeasureTheory Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The average over all rotations of one radius vector, including the zero vector. -/
theorem Real.circleAverage_eq_integral_toCircle (f : ℂ → F) (x z : ℂ) :
    Real.circleAverage f x ‖z‖ = ∫ t : UnitAddCircle, f (x + (t.toCircle : ℂ) * z) := by
  have h (θ : ℝ) : circleMap x ‖z‖ (θ + z.arg) = x + (Circle.exp θ : ℂ) * z := by
    rw [circleMap, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_left_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [Real.circleAverage_eq_integral_add z.arg, ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [h, AddCircle.toCircle_apply_mk, div_one, zero_add]
  rw [intervalIntegral.integral_comp_mul_left (fun θ : ℝ => f (x + (Circle.exp θ : ℂ) * z))
    (by positivity : 2 * Real.pi ≠ 0), mul_one, mul_zero]

variable [CompleteSpace F]

/-- An integrable function on the complex plane can be replaced by its
rotational mean without changing its integral. -/
theorem MeasureTheory.Integrable.integral_eq_of_rotation_mean {u v : ℂ → F}
    (hu : Integrable u) (h : ∀ᵐ z, ∫ t : UnitAddCircle, u ((t.toCircle : ℂ) * z) = v z) :
    ∫ z, u z = ∫ z, v z := by
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  refine hu.integral_eq_of_average (T := fun t : UnitAddCircle => fun z => (t.toCircle : ℂ) * z)
    ?_ (Filter.Eventually.of_forall fun t => (rotation t.toCircle).measurePreserving.map_eq) h
  exact (show Continuous (fun p : UnitAddCircle × ℂ => (p.1.toCircle : ℂ) * p.2) by
    fun_prop).measurable

theorem InnerProductSpace.HarmonicOnNhd.integral_toCircle {f : ℂ → F} {x z : ℂ} {R : ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.closedBall x R)) (hz : ‖z‖ ≤ R) :
    (∫ t : UnitAddCircle, f (x + (t.toCircle : ℂ) * z)) = f x := by
  rw [← Real.circleAverage_eq_integral_toCircle]
  exact (hf.mono (Metric.closedBall_subset_closedBall (by simpa using hz : |‖z‖| ≤ R))).circleAverage_eq

namespace InnerProductSpace.HarmonicOnNhd

variable {f : ℂ → F} {x : ℂ} {R : ℝ}

/-- The radial convolution identity only requires integrability of the product.
A radial weight may have a jump at the boundary of its support. -/
theorem integral_radial_smul_of_integrable
    (hf : HarmonicOnNhd f (Metric.closedBall x R))
    {κ : ℂ → ℝ} (hi : Integrable (fun z => κ z • f (x - z)))
    (hs : Function.support κ ⊆ Metric.closedBall (0 : ℂ) R)
    (hr : ∀ (t : Circle) (z : ℂ), κ (t * z) = κ z) :
    (∫ z, κ z • f (x - z)) = (∫ z, κ z) • f x := by
  rw [← integral_smul_const]
  apply hi.integral_eq_of_rotation_mean
  refine Filter.Eventually.of_forall fun z => ?_
  simp_rw [hr]
  by_cases hz : κ z = 0
  · simp [hz]
  have hzR : ‖-z‖ ≤ R := by
    simpa only [norm_neg, Metric.mem_closedBall, dist_zero_right] using hs hz
  rw [integral_smul]
  simpa only [mul_neg, ← sub_eq_add_neg] using
    congrArg (κ z • ·) (hf.integral_toCircle hzR)

theorem integral_radial_smul
    (hf : HarmonicOnNhd f (Metric.closedBall x R))
    {κ : ℂ → ℝ} (hκ : Continuous κ)
    (hκsupport : tsupport κ ⊆ Metric.closedBall (0 : ℂ) R)
    (hκradial : ∀ z : ℂ, κ z = κ (‖z‖ : ℂ)) :
    (∫ z, κ z • f (x - z)) = (∫ z, κ z) • f x := by
  have hs := (subset_tsupport κ).trans hκsupport
  refine hf.integral_radial_smul_of_integrable ?_ hs ?_
  · have hsub : Function.support (fun z => κ z • f (x - z)) ⊆ Metric.closedBall (0 : ℂ) R :=
      fun z hz => hs (fun h => hz (by simp [h]))
    apply (integrableOn_iff_integrable_of_support_subset hsub).mp
    refine (hκ.continuousOn.smul (hf.continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn ?_)).integrableOn_compact
        (isCompact_closedBall _ _)
    intro z hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  · intro t z
    rw [hκradial ((t : ℂ) * z), norm_mul, Circle.norm_coe, one_mul, ← hκradial z]

/-- The mean value formula for a closed disk, including degenerate disks. -/
theorem integral_closedBall (hf : HarmonicOnNhd f (Metric.closedBall x R)) :
    (∫ z in Metric.closedBall x R, f z) = volume.real (Metric.closedBall x R) • f x := by
  let B := Metric.closedBall (0 : ℂ) R
  let κ : ℂ → ℝ := B.indicator (fun _ => 1)
  have he : (fun z => κ z • f (x - z)) = B.indicator (fun z => f (x - z)) := by
    ext z
    by_cases h : z ∈ B <;> simp [κ, h]
  have hp : (fun z => x - z) ⁻¹' Metric.closedBall x R = Metric.closedBall (0 : ℂ) R := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hm := (volume : Measure ℂ).measurePreserving_sub_left x
  have hi : Integrable (fun z => κ z • f (x - z)) := by
    rw [he, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    refine (hf.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      ?_).integrableOn_compact (isCompact_closedBall _ _)
    intro z hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hr (t : Circle) (z : ℂ) : κ (t * z) = κ z := by
    simp [κ, B, Set.indicator, Metric.mem_closedBall]
  have h := hf.integral_radial_smul_of_integrable hi Set.support_indicator_subset hr
  rw [he, integral_indicator Metric.isClosed_closedBall.measurableSet] at h
  have hh := hm.setIntegral_preimage_emb
    (Homeomorph.subLeft x).toMeasurableEquiv.measurableEmbedding f (Metric.closedBall x R)
  rw [hp] at hh
  have hk : (∫ z, κ z) = volume.real (Metric.closedBall (0 : ℂ) R) := by
    unfold κ B
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const]
    simp
  have hv := hm.measure_preimage (show IsClosed (Metric.closedBall x R) from
    Metric.isClosed_closedBall).measurableSet.nullMeasurableSet
  rw [hp] at hv
  rw [← hh, h, hk, Measure.real, hv]
  rfl

/-- The value at the center is bounded in mean square by the whole disk. -/
theorem measure_mul_norm_sq_le_integral_norm_sq
    (hf : HarmonicOnNhd f (Metric.closedBall x R)) :
    volume.real (Metric.closedBall x R) * ‖f x‖ ^ 2 ≤
      ∫ z in Metric.closedBall x R, ‖f z‖ ^ 2 := by
  let μ := volume.restrict (Metric.closedBall x R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hf.continuousOn.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)).mpr
      ((hf.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _))
  have h := hi.norm_integral_sq_le_measure_mul_integral_norm_sq
  have he : μ.real univ = volume.real (Metric.closedBall x R) := by
    rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
  rw [he] at h
  have hm : (∫ z, f z ∂μ) = volume.real (Metric.closedBall x R) • f x :=
    hf.integral_closedBall
  rw [hm, norm_smul, Real.norm_of_nonneg measureReal_nonneg, mul_pow, sq, mul_assoc] at h
  have h₀ : 0 ≤ volume.real (Metric.closedBall x R) := measureReal_nonneg
  rcases h₀.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  · exact (mul_le_mul_iff_right₀ hp).mp h

end InnerProductSpace.HarmonicOnNhd
