/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Euclidean.SphericalCoordinates
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Longitude and signed latitude on the sphere

The uniform law on the unit sphere in three dimensions is normalized surface
measure. In meridian coordinates its image is the product of uniform longitude
on `[0, π]` and signed latitude with density `|cos φ| / 4` on `[-π, π]`.
The conditional distribution of either coordinate given the other is almost
everywhere its marginal law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

@[expose] public section

open MeasureTheory EuclideanSphere
open scoped ENNReal Pointwise ProbabilityTheory

namespace ProbabilityTheory

universe u

noncomputable section

/-- The uniform probability measure on the unit sphere in three-dimensional Euclidean space,
obtained by normalizing spherical surface measure. -/
def uniformUnitSphereThree :
    ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  FiniteMeasure.normalize ⟨(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere, inferInstance⟩

/-- The longitude law is Lebesgue measure conditioned on `[0, π]`. The endpoint change from `[0,
π)` is Lebesgue-null. -/
noncomputable def meridianLongitudeMeasure : Measure ℝ :=
  volume[|Set.Icc 0 Real.pi]

/-- The meridian longitude law has constant Lebesgue density `1 / π` on `[0, π]` and zero density
elsewhere. -/
theorem meridianLongitudeMeasure_eq_withDensity :
    meridianLongitudeMeasure =
      volume.withDensity
        (Set.indicator (Set.Icc 0 Real.pi) fun _ ↦ ENNReal.ofReal (1 / Real.pi)) := by
  calc
    meridianLongitudeMeasure = (volume (Set.Icc 0 Real.pi))⁻¹ • volume.restrict (Set.Icc 0 Real.pi) := by
      rfl
    _ = (volume.restrict (Set.Icc 0 Real.pi)).withDensity
          ((volume (Set.Icc 0 Real.pi))⁻¹ • (1 : ℝ → ℝ≥0∞)) := by
        rw [withDensity_smul _ measurable_one, withDensity_one]
    _ = volume.withDensity
          (Set.indicator (Set.Icc 0 Real.pi) ((volume (Set.Icc 0 Real.pi))⁻¹ • (1 : ℝ → ℝ≥0∞))) := by
        rw [← withDensity_indicator measurableSet_Icc]
    _ = volume.withDensity
          (Set.indicator (Set.Icc 0 Real.pi) fun _ ↦ ENNReal.ofReal (1 / Real.pi)) := by
        congr with x
        simp [Real.volume_Icc, Real.pi_pos, ENNReal.ofReal_inv_of_pos]

/-- The signed latitude law has Lebesgue density `φ ↦ |cos φ| / 4` on `[-π, π]` and zero
elsewhere. The endpoint change from `[-π, π)` is Lebesgue-null. -/
noncomputable def meridianLatitudeMeasure : Measure ℝ :=
  volume.withDensity
    (Set.indicator (Set.Icc (-Real.pi) Real.pi) fun φ ↦
      ENNReal.ofReal (|Real.cos φ| / 4))

/-- The signed meridian latitude law has Lebesgue density `|cos φ| / 4` on `[-π, π]` and zero
density elsewhere. -/
theorem meridianLatitudeMeasure_eq_withDensity :
    meridianLatitudeMeasure =
      volume.withDensity
        (Set.indicator (Set.Icc (-Real.pi) Real.pi) fun φ ↦
          ENNReal.ofReal (|Real.cos φ| / 4)) := rfl

/-- The latitude density `φ ↦ |cos φ| / 4` integrates to `1` on
`[-π, π]`. -/
private theorem integral_abs_cos_div_four_eq_one :
    ∫ φ in (-Real.pi)..Real.pi, |Real.cos φ| / 4 = 1 := by
  -- Proof comment: first reflect the negative half-interval to `[0, π]`, then split `[0, π]`
  -- at `π / 2` where the sign of `cos` changes exactly once.
  have hInt (a b : ℝ) : IntervalIntegrable (fun φ : ℝ ↦ |Real.cos φ| / 4) volume a b := by
    have hcos : Continuous fun φ : ℝ ↦ Real.cos φ := Real.continuous_cos
    simpa using (hcos.abs.div_const (4 : ℝ)).intervalIntegrable a b
  have hnegSplit :
      (∫ φ in (-Real.pi)..0, |Real.cos φ| / 4) + ∫ φ in 0..Real.pi, |Real.cos φ| / 4 =
        ∫ φ in (-Real.pi)..Real.pi, |Real.cos φ| / 4 := by
    refine intervalIntegral.integral_add_adjacent_intervals (hInt _ _) (hInt _ _)
  have hnegEq :
      ∫ φ in (-Real.pi)..0, |Real.cos φ| / 4 = ∫ φ in 0..Real.pi, |Real.cos φ| / 4 := by
    have hCompNeg :
        (∫ φ in 0..Real.pi, |Real.cos (-φ)| / 4) =
          ∫ φ in (-Real.pi)..0, |Real.cos φ| / 4 := by
      simpa using
        (@intervalIntegral.integral_comp_neg ℝ _ _ 0 Real.pi
          (fun φ : ℝ ↦ |Real.cos φ| / 4))
    calc
      ∫ φ in (-Real.pi)..0, |Real.cos φ| / 4
          = ∫ φ in 0..Real.pi, |Real.cos (-φ)| / 4 := by simpa using hCompNeg.symm
      _ = ∫ φ in 0..Real.pi, |Real.cos φ| / 4 := by
        refine intervalIntegral.integral_congr ?_
        intro φ hφ
        simp [Real.cos_neg]
  have hposSplit :
      (∫ φ in 0..(Real.pi / 2), |Real.cos φ| / 4) +
          ∫ φ in (Real.pi / 2)..Real.pi, |Real.cos φ| / 4 =
        ∫ φ in 0..Real.pi, |Real.cos φ| / 4 := by
    refine intervalIntegral.integral_add_adjacent_intervals (hInt _ _) (hInt _ _)
  have hleft : ∫ φ in 0..(Real.pi / 2), |Real.cos φ| / 4 = 1 / 4 := by
    -- Proof comment: on `[0, π / 2]`, cosine is nonnegative, so the absolute value drops.
    calc
      ∫ φ in 0..(Real.pi / 2), |Real.cos φ| / 4
          = ∫ φ in 0..(Real.pi / 2), Real.cos φ / 4 := by
              refine intervalIntegral.integral_congr ?_
              intro φ hφ
              have hφ' : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
                simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] using hφ
              have hlow : -(Real.pi / 2) ≤ φ := by
                have hneg : -(Real.pi / 2) ≤ (0 : ℝ) := by
                  nlinarith [Real.pi_pos]
                exact le_trans hneg hφ'.1
              have hφ'' : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hlow, hφ'.2⟩
              simp [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hφ'')]
      _ = (∫ φ in 0..(Real.pi / 2), Real.cos φ) / 4 := by
            rw [intervalIntegral.integral_div]
      _ = 1 / 4 := by
            rw [integral_cos]
            norm_num [Real.sin_pi_div_two]
  have hright : ∫ φ in (Real.pi / 2)..Real.pi, |Real.cos φ| / 4 = 1 / 4 := by
    -- Proof comment: on `[π / 2, π]`, cosine is nonpositive, so `|cos| = -cos`.
    have hpiHalfLePi : Real.pi / 2 ≤ Real.pi := by
      nlinarith [Real.pi_pos]
    calc
      ∫ φ in (Real.pi / 2)..Real.pi, |Real.cos φ| / 4
          = ∫ φ in (Real.pi / 2)..Real.pi, (-Real.cos φ) / 4 := by
              refine intervalIntegral.integral_congr ?_
              intro φ hφ
              have hφ' : φ ∈ Set.Icc (Real.pi / 2) Real.pi := by
                simpa [Set.uIcc_of_le hpiHalfLePi] using hφ
              have hcos : Real.cos φ ≤ 0 := by
                refine Real.cos_nonpos_of_pi_div_two_le_of_le hφ'.1 ?_
                linarith [hφ'.2, Real.pi_pos]
              simp [abs_of_nonpos hcos]
      _ = -(∫ φ in (Real.pi / 2)..Real.pi, Real.cos φ) / 4 := by
            rw [intervalIntegral.integral_div, intervalIntegral.integral_neg]
      _ = 1 / 4 := by
            rw [integral_cos]
            norm_num [Real.sin_pi_div_two]
  have hpos : ∫ φ in 0..Real.pi, |Real.cos φ| / 4 = 1 / 2 := by
    linarith [hposSplit, hleft, hright]
  linarith [hnegSplit, hnegEq, hpos]

/-- The conditioned Lebesgue longitude law has total mass one. -/
instance instIsProbabilityMeasureMeridianLongitudeMeasure :
    IsProbabilityMeasure meridianLongitudeMeasure := by
  exact cond_isProbabilityMeasure_of_finite
    (by
      exact ne_of_gt <| by
        simpa [Real.volume_Icc] using (ENNReal.ofReal_pos.mpr Real.pi_pos))
    (by simp [Real.volume_Icc])

/-- The absolute-cosine latitude law has total mass one. -/
instance instIsProbabilityMeasureMeridianLatitudeMeasure :
    IsProbabilityMeasure meridianLatitudeMeasure := by
  -- Proof comment: rewrite the total mass by `withDensity_apply`, then convert the restricted
  -- integral on `[-π, π]` to the interval integral already computed above.
  refine ⟨?_⟩
  rw [meridianLatitudeMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    lintegral_indicator measurableSet_Icc]
  simp only [Measure.restrict_univ]
  let f : ℝ → ℝ := fun φ ↦ |Real.cos φ| / 4
  change ∫⁻ φ, ENNReal.ofReal (f φ) ∂volume.restrict (Set.Icc (-Real.pi) Real.pi) = 1
  have hle : -Real.pi ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hfiInterval : IntervalIntegrable f volume (-Real.pi) Real.pi := by
    have hcos : Continuous fun φ : ℝ ↦ Real.cos φ := Real.continuous_cos
    simpa [f] using (hcos.abs.div_const (4 : ℝ)).intervalIntegrable (-Real.pi) Real.pi
  have hfi : Integrable f (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    rw [show Integrable f (volume.restrict (Set.Icc (-Real.pi) Real.pi)) ↔
        IntervalIntegrable f volume (-Real.pi) Real.pi by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
          rfl]
    exact hfiInterval
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f := by
    filter_upwards with φ
    have hnonneg : 0 ≤ |Real.cos φ| := abs_nonneg _
    positivity
  rw [← ENNReal.ofReal_one, ← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  have hset :
      ∫ φ, f φ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi) = 1 := by
    calc
      ∫ φ, f φ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi)
          = ∫ φ in Set.Icc (-Real.pi) Real.pi, f φ ∂volume := by
              rfl
      _ = ∫ φ in Set.Ioc (-Real.pi) Real.pi, f φ ∂volume := by
            rw [integral_Icc_eq_integral_Ioc']
            simp
      _ = ∫ φ in (-Real.pi)..Real.pi, f φ := by
            symm
            exact intervalIntegral.integral_of_le hle
      _ = 1 := by
            rw [show (∫ φ in (-Real.pi)..Real.pi, f φ) =
                ∫ φ in (-Real.pi)..Real.pi, |Real.cos φ| / 4 by
                  rfl]
            exact integral_abs_cos_div_four_eq_one
  simp [hset]

/-- On the interior chart away from the poles, the cone point belongs to the cone over a meridian
coordinate rectangle exactly when its two angular coordinates belong to that rectangle. -/
private theorem meridianConeMap_mem_rectangleCone_iff
    (s t : Set ℝ) {p : (EuclideanSpace ℝ (Fin 3))}
    (hp0 : p 0 ∈ Set.Ioo (0 : ℝ) 1) (hp1 : p 1 ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hp2 : p 2 ∈ Set.Ioo (-Real.pi) Real.pi) (hcos : Real.cos (p 2) ≠ 0) :
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
    meridianConeMap p ∈ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A) ↔ p 1 ∈ s ∧ p 2 ∈ t := by
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
    (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
  change meridianConeMap p ∈ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A) ↔ p 1 ∈ s ∧ p 2 ∈ t
  have hcoords := meridianCoordinates_ofLongitudeLatitude_of_cos_ne_zero hp1 hp2 hcos
  have hnormSphere : ‖(ofLongitudeLatitude (p 1) (p 2) : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm, sub_zero] using
      (ofLongitudeLatitude (p 1) (p 2)).2
  constructor
  · intro hpCone
    rcases hpCone with ⟨r, hr, y, ⟨x, hxA, rfl⟩, hyEq⟩
    have hxNorm : ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm, sub_zero] using x.2
    have hr_eq : r = p 0 := by
      have hnorm := congrArg norm hyEq
      rw [norm_smul, hxNorm, Real.norm_eq_abs, abs_of_pos hr.1, meridianConeMap,
        norm_smul, hnormSphere, Real.norm_eq_abs, abs_of_pos hp0.1] at hnorm
      simpa using hnorm
    have hxEq : x = ofLongitudeLatitude (p 1) (p 2) := by
      apply Subtype.ext
      rw [meridianConeMap, hr_eq] at hyEq
      exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (by linarith [hp0.1]) hyEq
    have hxCoords : meridianLongitude x = p 1 ∧ meridianLatitude x = p 2 := by
      simpa [hxEq] using hcoords
    change meridianLongitude x ∈ s ∧ meridianLatitude x ∈ t at hxA
    simpa [hxCoords.1, hxCoords.2] using hxA
  · intro hpst
    have hxA : ofLongitudeLatitude (p 1) (p 2) ∈ A := by
      change
        meridianLongitude (ofLongitudeLatitude (p 1) (p 2)) ∈ s ∧
          meridianLatitude (ofLongitudeLatitude (p 1) (p 2)) ∈ t
      simpa [hcoords.1, hcoords.2] using hpst
    refine ⟨p 0, hp0, (ofLongitudeLatitude (p 1) (p 2) : (EuclideanSpace ℝ (Fin 3))), ?_, ?_⟩
    · exact ⟨ofLongitudeLatitude (p 1) (p 2), hxA, rfl⟩
    · simp [meridianConeMap]

/-- The longitude factor over `(0, π)` is `π` times the meridian
longitude measure. -/
private theorem longitudeIndicator_lintegral_eq_pi_mul_apply
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        Set.indicator s (fun _ ↦ (1 : ℝ≥0∞)) θ ∂volume) =
      ENNReal.ofReal Real.pi * meridianLongitudeMeasure s := by
  -- Proof comment: both sides are the Lebesgue mass of `s` inside the longitude strip; the right
  -- side rewrites through the explicit uniform density on `[0, π]`.
  have hMeasIndicator :
      Measurable
        (Set.indicator (Set.Icc (0 : ℝ) Real.pi) fun _ : ℝ ↦ ENNReal.ofReal (1 / Real.pi)) := by
    exact measurable_const.indicator measurableSet_Icc
  have hRestr :
      volume (s ∩ Set.Ioo (0 : ℝ) Real.pi) = volume (s ∩ Set.Icc (0 : ℝ) Real.pi) := by
    refine measure_congr ?_
    have hIooIcc :
        Set.Ioo (0 : ℝ) Real.pi =ᵐ[volume] Set.Icc (0 : ℝ) Real.pi := Ioo_ae_eq_Icc
    filter_upwards [hIooIcc] with θ hθ
    exact propext
      ⟨fun hsθ ↦ ⟨hsθ.1, hθ.mp hsθ.2⟩,
        fun hsθ ↦ ⟨hsθ.1, hθ.mpr hsθ.2⟩⟩
  have hMeasure :
      meridianLongitudeMeasure s =
        ENNReal.ofReal (1 / Real.pi) * volume (s ∩ Set.Icc (0 : ℝ) Real.pi) := by
    rw [meridianLongitudeMeasure_eq_withDensity, withDensity_apply _ hs, ← lintegral_indicator hs]
    simp [Set.indicator_indicator, hs, measurableSet_Icc, Set.inter_assoc, Set.inter_left_comm,
      Set.inter_comm, hMeasIndicator, Real.pi_pos.ne']
  calc
    (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        Set.indicator s (fun _ ↦ (1 : ℝ≥0∞)) θ ∂volume)
        = volume (s ∩ Set.Ioo (0 : ℝ) Real.pi) := by
            rw [← lintegral_indicator measurableSet_Ioo]
            simp [Set.indicator_indicator, hs, measurableSet_Ioo, Set.inter_assoc,
              Set.inter_left_comm, Set.inter_comm]
    _ = volume (s ∩ Set.Icc (0 : ℝ) Real.pi) := hRestr
    _ = ENNReal.ofReal Real.pi * meridianLongitudeMeasure s := by
          rw [hMeasure]
          have hmul : ENNReal.ofReal Real.pi * ENNReal.ofReal (1 / Real.pi) = 1 := by
            rw [← ENNReal.ofReal_mul]
            · simp [Real.pi_pos.ne']
            · positivity
          rw [← mul_assoc, hmul, one_mul]

/-- The weighted latitude integral on `(-π, π)` is exactly four times
the meridian latitude measure. -/
private theorem latitudeWeightedIntegral_eq_four_mul_apply
    (t : Set ℝ) (ht : MeasurableSet t) :
    (∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
        Set.indicator t (fun φ ↦ ENNReal.ofReal |Real.cos φ|) φ ∂volume)
      = 4 * meridianLatitudeMeasure t := by
  -- Proof comment: first rewrite `meridianLatitudeMeasure` by its `withDensity` definition and
  -- pull the constant factor `4` inside the integral.
  symm
  calc
    4 * meridianLatitudeMeasure t
        = 4 * ∫⁻ φ in t,
            Set.indicator (Set.Icc (-Real.pi) Real.pi)
              (fun φ ↦ ENNReal.ofReal (|Real.cos φ| / 4)) φ ∂volume := by
            rw [meridianLatitudeMeasure_eq_withDensity, withDensity_apply _ ht]
    _ = ∫⁻ φ in t,
          (4 : ℝ≥0∞) *
            Set.indicator (Set.Icc (-Real.pi) Real.pi)
              (fun φ ↦ ENNReal.ofReal (|Real.cos φ| / 4)) φ ∂volume := by
            let g : ℝ → ℝ := fun φ ↦ |Real.cos φ| / 4
            have hg : Measurable g := by
              fun_prop
            have hIndicator :
                Measurable
                  (Set.indicator (Set.Icc (-Real.pi) Real.pi)
                    (fun φ ↦ ENNReal.ofReal (g φ))) :=
              hg.ennreal_ofReal.indicator measurableSet_Icc
            rw [← lintegral_const_mul (4 : ℝ≥0∞) hIndicator]
    _ = ∫⁻ φ in t,
          Set.indicator (Set.Icc (-Real.pi) Real.pi)
            (fun φ ↦ ENNReal.ofReal |Real.cos φ|) φ ∂volume := by
            refine lintegral_congr ?_
            intro φ
            by_cases hφ : φ ∈ Set.Icc (-Real.pi) Real.pi
            · have hmul : 4 * (|Real.cos φ| / 4) = |Real.cos φ| := by ring
              calc
                (4 : ℝ≥0∞) *
                    Set.indicator (Set.Icc (-Real.pi) Real.pi)
                      (fun φ ↦ ENNReal.ofReal (|Real.cos φ| / 4)) φ
                    = (4 : ℝ≥0∞) * ENNReal.ofReal (|Real.cos φ| / 4) := by
                        simp [hφ]
                _ = ENNReal.ofReal (4 * (|Real.cos φ| / 4)) := by
                      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul]
                      positivity
                _ = ENNReal.ofReal |Real.cos φ| := by rw [hmul]
                _ = Set.indicator (Set.Icc (-Real.pi) Real.pi)
                      (fun φ ↦ ENNReal.ofReal |Real.cos φ|) φ := by
                        simp [hφ]
            · simp [hφ]
    _ = ∫⁻ φ,
          Set.indicator (t ∩ Set.Icc (-Real.pi) Real.pi)
            (fun φ ↦ ENNReal.ofReal |Real.cos φ|) φ ∂volume := by
            rw [← lintegral_indicator ht]
            refine lintegral_congr ?_
            intro φ
            simp [Set.indicator_indicator, Set.inter_comm, Set.inter_left_comm, Set.inter_assoc]
    _ = ∫⁻ φ,
          Set.indicator (t ∩ Set.Ioo (-Real.pi) Real.pi)
            (fun φ ↦ ENNReal.ofReal |Real.cos φ|) φ ∂volume := by
            refine lintegral_congr_ae ?_
            have hIooIcc :
                Set.Ioo (-Real.pi) Real.pi =ᵐ[volume] Set.Icc (-Real.pi) Real.pi :=
              Ioo_ae_eq_Icc
            filter_upwards [hIooIcc] with φ hφ
            by_cases htφ : φ ∈ t
            · have hiff : φ ∈ Set.Icc (-Real.pi) Real.pi ↔ φ ∈ Set.Ioo (-Real.pi) Real.pi := by
                rw [show (φ ∈ Set.Ioo (-Real.pi) Real.pi) =
                  (φ ∈ Set.Icc (-Real.pi) Real.pi) from hφ]
              by_cases hIcc : φ ∈ Set.Icc (-Real.pi) Real.pi
              · have hIoo : φ ∈ Set.Ioo (-Real.pi) Real.pi := hiff.mp hIcc
                simp [Set.indicator_indicator, Set.mem_inter_iff, htφ, hIcc, hIoo]
              · have hIoo : φ ∉ Set.Ioo (-Real.pi) Real.pi := by
                  intro hIoo
                  exact hIcc (hiff.mpr hIoo)
                simp [Set.indicator_indicator, Set.mem_inter_iff, htφ, hIcc, hIoo]
            · simp [htφ]
    _ = ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
          Set.indicator t (fun φ ↦ ENNReal.ofReal |Real.cos φ|) φ ∂volume := by
            rw [← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr ?_
            intro φ
            simp [Set.indicator_indicator, Set.inter_comm, Set.inter_left_comm, Set.inter_assoc]

/-- Each Cartesian coordinate hyperplane in three-dimensional Euclidean space has zero Lebesgue
measure. -/
-- Semantic recall: use `PiLp.volume_preserving_toLp` to transport to functions and then
-- `Measure.pi_hyperplane` for the coordinate fiber.
private theorem volume_coordinateHyperplane_eq_zero (i : Fin 3) (c : ℝ) :
    volume {x : (EuclideanSpace ℝ (Fin 3)) | x i = c} = 0 := by
  have hcoord : Measurable fun x : (EuclideanSpace ℝ (Fin 3)) ↦ x i := by
    fun_prop
  have hmeas : MeasurableSet {x : (EuclideanSpace ℝ (Fin 3)) | x i = c} := by
    rw [show ({x : (EuclideanSpace ℝ (Fin 3)) | x i = c} : Set (EuclideanSpace ℝ (Fin 3))) = ((fun x : (EuclideanSpace ℝ (Fin 3)) ↦ x i) ⁻¹' ({c} : Set ℝ)) by
      ext x
      simp]
    exact hcoord (measurableSet_singleton c)
  let μ : Fin 3 → Measure ℝ := fun _ ↦ volume
  have hhyperplane : Measure.pi μ {f : ∀ j : Fin 3, ℝ | f i = c} = 0 := by
    simpa [μ] using (Measure.pi_hyperplane μ i c)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hmeas.nullMeasurableSet]
  simpa [Set.preimage, volume_pi, μ] using hhyperplane

/-- After trimming away the endpoint and pole fibers, the cone over the
open spherical rectangle is exactly the image of the explicit cone chart. -/
private theorem openRectangleCone_eq_meridianConeMap_image
    (s t : Set ℝ) :
    let A₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      meridianLongitude x ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
        meridianLatitude x ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
          Real.cos (meridianLatitude x) ≠ 0
    let D : Set (EuclideanSpace ℝ (Fin 3)) := fun p : (EuclideanSpace ℝ (Fin 3)) ↦
      p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
        p 1 ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
          p 2 ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
            Real.cos (p 2) ≠ 0
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A₀) = meridianConeMap '' D := by
  let A₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
    meridianLongitude x ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
      meridianLatitude x ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
        Real.cos (meridianLatitude x) ≠ 0
  let D : Set (EuclideanSpace ℝ (Fin 3)) := fun p : (EuclideanSpace ℝ (Fin 3)) ↦
    p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      p 1 ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
        p 2 ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
          Real.cos (p 2) ≠ 0
  change Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A₀) = meridianConeMap '' D
  ext y
  constructor
  · intro hy
    rcases hy with ⟨r, hr, z, ⟨x, hxA0, rfl⟩, rfl⟩
    let p : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 fun i : Fin 3 ↦
      if i = 0 then r else if i = 1 then meridianLongitude x else meridianLatitude x
    have hp0 : p 0 = r := by
      simp [p]
    have hp1 : p 1 = meridianLongitude x := by
      simp [p]
    have hp2 : p 2 = meridianLatitude x := by
      simp [p]
    have hpD : p ∈ D := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hp0] using hr
      · simpa [hp1] using hxA0.1
      · simpa [hp2] using hxA0.2.1
      · simpa [hp2] using hxA0.2.2
    refine ⟨p, hpD, ?_⟩
    -- Proof comment: the coordinate witness uses the canonical longitude/latitude of `x`, and the
    -- reconstruction theorem identifies the chart point with `x` itself.
    rw [meridianConeMap, hp0, hp1, hp2]
    exact congrArg (fun z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ r • (z : (EuclideanSpace ℝ (Fin 3))))
      (ofLongitudeLatitude_meridianCoordinates x)
  · intro hy
    rcases hy with ⟨p, hpD, rfl⟩
    refine ⟨p 0, hpD.1, (ofLongitudeLatitude (p 1) (p 2) : (EuclideanSpace ℝ (Fin 3))), ?_, ?_⟩
    · have hcoords := meridianCoordinates_ofLongitudeLatitude_of_cos_ne_zero
        hpD.2.1.2 hpD.2.2.1.2 hpD.2.2.2
      have hxA0 : ofLongitudeLatitude (p 1) (p 2) ∈ A₀ := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [hcoords.1] using hpD.2.1
        · simpa [hcoords.2] using hpD.2.2.1
        · simpa [hcoords.2] using hpD.2.2.2
      exact ⟨ofLongitudeLatitude (p 1) (p 2), hxA0, rfl⟩
    · simp [meridianConeMap]

/-- Every removed boundary point of the spherical rectangle lies on one
of the coordinate hyperplanes `x₁ = 0` or `x₂ = 0`. -/
private theorem boundaryRectangleCone_subset_coordinateHyperplanes
    (s t : Set ℝ) :
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
    let A₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      meridianLongitude x ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
        meridianLatitude x ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
          Real.cos (meridianLatitude x) ≠ 0
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (A \ A₀)) ⊆
      {y : (EuclideanSpace ℝ (Fin 3)) | y 1 = 0} ∪ {y : (EuclideanSpace ℝ (Fin 3)) | y 2 = 0} := by
  dsimp
  intro y hy
  rcases hy with ⟨r, hr, _, ⟨x, hxBoundary, rfl⟩, rfl⟩
  have hxθFormula :
      ((x : (EuclideanSpace ℝ (Fin 3))) 1) =
        Real.sin (meridianLongitude x) * Real.cos (meridianLatitude x) := by
    -- Proof comment: rewrite the second coordinate using the reconstructed longitude/latitude
    -- parametrization of `x`.
    have hrepr := congrArg (fun z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ ((z : (EuclideanSpace ℝ (Fin 3))) 1))
      (ofLongitudeLatitude_meridianCoordinates x)
    simpa [ofLongitudeLatitude] using hrepr.symm
  have hxφFormula : ((x : (EuclideanSpace ℝ (Fin 3))) 2) = Real.sin (meridianLatitude x) := by
    -- Proof comment: the third Cartesian coordinate is exactly the latitude sine.
    have hrepr := congrArg (fun z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ ((z : (EuclideanSpace ℝ (Fin 3))) 2))
      (ofLongitudeLatitude_meridianCoordinates x)
    simpa [ofLongitudeLatitude] using hrepr.symm
  have hxθIcc := meridianLongitude_mem_Icc x
  have hxφIcc := meridianLatitude_mem_Icc x
  have hxRect :
      meridianLongitude x ∈ s ∧ meridianLatitude x ∈ t := by
    exact hxBoundary.1
  by_cases hθ :
      meridianLongitude x ∈ Set.Ioo (0 : ℝ) Real.pi
  · by_cases hφ :
        meridianLatitude x ∈ Set.Ioo (-Real.pi) Real.pi
    · have hcosZero : Real.cos (meridianLatitude x) = 0 := by
        by_contra hcosZero
        exact hxBoundary.2 ⟨⟨hxRect.1, hθ⟩, ⟨hxRect.2, hφ⟩, hcosZero⟩
      left
      -- Proof comment: after the interval endpoints are excluded, only the pole slice remains,
      -- and there the second coordinate vanishes because `cos φ = 0`.
      simp [smul_eq_mul, hxθFormula, hcosZero]
    · right
      have hφEnds :
          meridianLatitude x = -Real.pi ∨ meridianLatitude x = Real.pi := by
        have hnot : ¬(-Real.pi < meridianLatitude x ∧ meridianLatitude x < Real.pi) := by
          simpa [Set.mem_Ioo] using hφ
        rcases hxφIcc with ⟨hφlo, hφhi⟩
        rcases not_and_or.mp hnot with hleft | hright
        · left
          linarith
        · right
          linarith
      rcases hφEnds with hφEq | hφEq
      · simp [smul_eq_mul, hxφFormula, hφEq]
      · simp [smul_eq_mul, hxφFormula, hφEq]
  · left
    have hθEnds :
        meridianLongitude x = 0 ∨ meridianLongitude x = Real.pi := by
      have hnot : ¬(0 < meridianLongitude x ∧ meridianLongitude x < Real.pi) := by
        simpa [Set.mem_Ioo] using hθ
      rcases hxθIcc with ⟨hθlo, hθhi⟩
      rcases not_and_or.mp hnot with hleft | hright
      · left
        linarith
      · right
        linarith
    -- Proof comment: the longitude endpoint fibers are meridians with `x₁ = 0`.
    rcases hθEnds with hθEq | hθEq
    · simp [smul_eq_mul, hxθFormula, hθEq]
    · simp [smul_eq_mul, hxθFormula, hθEq]

/-- The cone over the removed boundary fibers has zero Lebesgue
volume because it is contained in two coordinate hyperplanes. -/
private theorem boundaryRectangleConeVolume_eq_zero
    (s t : Set ℝ) :
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
    let A₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      meridianLongitude x ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
        meridianLatitude x ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
          Real.cos (meridianLatitude x) ≠ 0
    volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (A \ A₀))) = 0 := by
  dsimp
  refine measure_mono_null
    (boundaryRectangleCone_subset_coordinateHyperplanes s t) ?_
  -- Proof comment: each coordinate hyperplane has zero volume, so their finite union does too.
  simpa using
    measure_union_null (volume_coordinateHyperplane_eq_zero 1 0)
      (volume_coordinateHyperplane_eq_zero 2 0)

/-- A product of three one-coordinate densities factors under the
ambient Lebesgue measure on `ℝ^3`. -/
private theorem lintegral_finThree_prod
    (f0 f1 f2 : ℝ → ℝ≥0∞) (hf0 : Measurable f0) (hf1 : Measurable f1) (hf2 : Measurable f2) :
    ∫⁻ x : Fin 3 → ℝ, f0 (x 0) * f1 (x 1) * f2 (x 2) ∂volume =
      (∫⁻ r, f0 r ∂volume) * (∫⁻ θ, f1 θ ∂volume) * ∫⁻ φ, f2 φ ∂volume := by
  let g : (Fin 2 → ℝ) → ℝ≥0∞ := fun y ↦ f1 (y 0) * f2 (y 1)
  have hg : Measurable g := by
    -- Proof comment: the tail factor only depends on the second and third coordinates, so it is
    -- measurable by composition with the two coordinate projections.
    exact (hf1.comp (measurable_pi_apply 0)).mul (hf2.comp (measurable_pi_apply 1))
  have hsplit0 := ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm)
  rw [← hsplit0.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  -- Proof comment: split the first coordinate off as a genuine product space.
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.cons,
    Fin.zero_succAbove]
  have hIntegrand :
      (fun a : ℝ × (Fin 2 → ℝ) ↦
        f0 a.1 * f1 (Fin.cases a.1 a.2 1) * f2 (Fin.cases a.1 a.2 2)) =
      (fun a : ℝ × (Fin 2 → ℝ) ↦ f0 a.1 * g a.2) := by
    funext a
    have h1 : Fin.cases a.1 a.2 1 = a.2 0 := rfl
    have h2 : Fin.cases a.1 a.2 2 = a.2 1 := rfl
    rw [h1, h2]
    simp [g, mul_assoc]
  rw [hIntegrand]
  rw [show (volume : Measure (ℝ × (Fin 2 → ℝ))) = (volume : Measure ℝ).prod volume by rfl]
  rw [lintegral_prod_mul hf0.aemeasurable hg.aemeasurable]
  have hsplit1 := ((MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm)
  have htail :
      ∫⁻ y : Fin 2 → ℝ, g y ∂volume = (∫⁻ θ, f1 θ ∂volume) * ∫⁻ φ, f2 φ ∂volume := by
    rw [← hsplit1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    -- Proof comment: the remaining two coordinates are exactly an `ℝ × ℝ` product.
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons, g]
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume by rfl]
    rw [lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable]
  rw [htail]
  ac_rfl

/-- The radial factor `r ↦ r^2` on `(0, 1)` integrates to `1 / 3`
with respect to Lebesgue measure. -/
private theorem radialSquareIndicator_lintegral :
    ∫⁻ r, Set.indicator (Set.Ioo (0 : ℝ) 1) (fun r ↦ ENNReal.ofReal (r ^ 2)) r ∂volume =
      ENNReal.ofReal (1 / 3 : ℝ) := by
  calc
    ∫⁻ r, Set.indicator (Set.Ioo (0 : ℝ) 1) (fun r ↦ ENNReal.ofReal (r ^ 2)) r ∂volume
        = ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂volume := by
            rw [← lintegral_indicator measurableSet_Ioo]
    _ = Measure.volumeIoiPow 2 (Set.Iio ⟨(1 : ℝ), Set.mem_Ioi.2 one_pos⟩) := by
          rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
            setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ ↦ ENNReal.ofReal (a ^ 2),
            Set.image_subtype_val_Ioi_Iio]
    _ = ENNReal.ofReal (1 / 3 : ℝ) := by
          have h := Measure.volumeIoiPow_apply_Iio 2 ⟨(1 : ℝ), Set.mem_Ioi.2 one_pos⟩
          norm_num at h ⊢
          exact h

/-- The cone over a measurable meridian coordinate rectangle has volume equal to the unit ball
volume times the product of the two marginal masses. -/
private theorem meridianRectangleCone_volume
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
    volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)) =
      volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) * meridianLongitudeMeasure s *
        meridianLatitudeMeasure t := by
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
    (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
  let A₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
    meridianLongitude x ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
      meridianLatitude x ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
        Real.cos (meridianLatitude x) ≠ 0
  let D : Set (EuclideanSpace ℝ (Fin 3)) := fun p : (EuclideanSpace ℝ (Fin 3)) ↦
    p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      p 1 ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi ∧
        p 2 ∈ t ∩ Set.Ioo (-Real.pi) Real.pi ∧
          Real.cos (p 2) ≠ 0
  let coneA : Set (EuclideanSpace ℝ (Fin 3)) := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)
  let coneA₀ : Set (EuclideanSpace ℝ (Fin 3)) := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A₀)
  let coneBoundary : Set (EuclideanSpace ℝ (Fin 3)) := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (A \ A₀))
  change volume coneA = volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) *
    meridianLongitudeMeasure s * meridianLatitudeMeasure t
  have hconeA₀_subset : coneA₀ ⊆ coneA := by
    intro y hy
    rcases hy with ⟨r, hr, _, ⟨x, hxA₀, rfl⟩, rfl⟩
    have hxA : x ∈ A := by
      change meridianLongitude x ∈ s ∧ meridianLatitude x ∈ t
      exact ⟨hxA₀.1.1, hxA₀.2.1.1⟩
    exact ⟨r, hr, (x : (EuclideanSpace ℝ (Fin 3))), ⟨x, hxA, rfl⟩, rfl⟩
  have hcone_subset : coneA ⊆ coneA₀ ∪ coneBoundary := by
    intro y hy
    rcases hy with ⟨r, hr, _, ⟨x, hxA, rfl⟩, rfl⟩
    by_cases hxA₀ : x ∈ A₀
    · left
      exact ⟨r, hr, (x : (EuclideanSpace ℝ (Fin 3))), ⟨x, hxA₀, rfl⟩, rfl⟩
    · right
      exact ⟨r, hr, (x : (EuclideanSpace ℝ (Fin 3))), ⟨x, ⟨hxA, hxA₀⟩, rfl⟩, rfl⟩
  have hboundary_null : volume coneBoundary = 0 := by
    simpa [A, A₀, coneBoundary] using boundaryRectangleConeVolume_eq_zero s t
  have hcone_le : volume coneA ≤ volume coneA₀ := by
    calc
      volume coneA ≤ volume (coneA₀ ∪ coneBoundary) := measure_mono hcone_subset
      _ ≤ volume coneA₀ + volume coneBoundary := measure_union_le _ _
      _ = volume coneA₀ := by rw [hboundary_null, add_zero]
  have hcone_ge : volume coneA₀ ≤ volume coneA := measure_mono hconeA₀_subset
  have hDmeas : MeasurableSet D := by
    have h0 : Measurable fun p : (EuclideanSpace ℝ (Fin 3)) ↦ p 0 := by fun_prop
    have h1 : Measurable fun p : (EuclideanSpace ℝ (Fin 3)) ↦ p 1 := by fun_prop
    have h2 : Measurable fun p : (EuclideanSpace ℝ (Fin 3)) ↦ p 2 := by fun_prop
    have hcos : Measurable fun p : (EuclideanSpace ℝ (Fin 3)) ↦ Real.cos (p 2) := by fun_prop
    refine h0 (measurableSet_Ioo) |>.inter ?_
    refine (h1 ((hs.inter measurableSet_Ioo))).inter ?_
    refine (h2 (ht.inter measurableSet_Ioo)).inter ?_
    exact (hcos (measurableSet_singleton 0)).compl
  have hInj : Set.InjOn meridianConeMap D :=
    injOn_meridianConeMap.mono fun p hp ↦ by
      exact ⟨hp.1, hp.2.1.2, hp.2.2.1.2, hp.2.2.2⟩
  have himage :
      volume (meridianConeMap '' D) =
        ∫⁻ p in D,
          ENNReal.ofReal
            |(((Matrix.toEuclideanLin (meridianConeJacobian p)).toContinuousLinearMap).det)|
            ∂volume := by
    simpa using
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) (s := D)
        (f := meridianConeMap)
        (f' := fun p ↦
          (Matrix.toEuclideanLin (meridianConeJacobian p)).toContinuousLinearMap)
        hDmeas
        (fun p hp ↦ (hasFDerivAt_meridianConeMap p).hasFDerivWithinAt)
        hInj
        (fun _ ↦ 1))
  have himage' :
      volume (meridianConeMap '' D) =
        ∫⁻ p in D, ENNReal.ofReal |(meridianConeJacobian p).det| ∂volume := by
    simpa [abs_det_toEuclideanLin_meridianConeJacobian] using himage
  have hconeA₀_image :
      coneA₀ = meridianConeMap '' D := by
    simpa [A₀, D, coneA₀] using openRectangleCone_eq_meridianConeMap_image s t
  have hconeA₀ :
      volume coneA₀ =
        ∫⁻ p in D,
          ENNReal.ofReal |(meridianConeJacobian p).det| ∂volume := by
    rw [hconeA₀_image]
    exact himage'
  let f0 : ℝ → ℝ≥0∞ :=
    Set.indicator (Set.Ioo (0 : ℝ) 1) fun r ↦ ENNReal.ofReal (r ^ 2)
  let f1 : ℝ → ℝ≥0∞ :=
    Set.indicator (s ∩ Set.Ioo (0 : ℝ) Real.pi) fun _ ↦ (1 : ℝ≥0∞)
  let f2 : ℝ → ℝ≥0∞ :=
    Set.indicator (t ∩ Set.Ioo (-Real.pi) Real.pi) fun φ ↦ ENNReal.ofReal |Real.cos φ|
  have hf0 : Measurable f0 := by
    simpa [f0] using (measurable_id.pow_const 2).ennreal_ofReal.indicator measurableSet_Ioo
  have hf1 : Measurable f1 := measurable_const.indicator (hs.inter measurableSet_Ioo)
  have hf2 : Measurable f2 := by
    exact (Real.continuous_cos.abs.measurable.ennreal_ofReal).indicator (ht.inter measurableSet_Ioo)
  have hfactor :
      ∫⁻ p : (EuclideanSpace ℝ (Fin 3)), f0 (p 0) * f1 (p 1) * f2 (p 2) ∂volume =
        (∫⁻ r, f0 r ∂volume) * (∫⁻ θ, f1 θ ∂volume) * ∫⁻ φ, f2 φ ∂volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toHomeomorph.measurableEmbedding]
    simpa [f0, f1, f2] using lintegral_finThree_prod f0 f1 f2 hf0 hf1 hf2
  have hconeA₀' :
      volume coneA₀ = ∫⁻ p : (EuclideanSpace ℝ (Fin 3)), f0 (p 0) * f1 (p 1) * f2 (p 2) ∂volume := by
    rw [hconeA₀, ← lintegral_indicator hDmeas]
    refine lintegral_congr ?_
    intro p
    by_cases hp0 : p 0 ∈ Set.Ioo (0 : ℝ) 1
    · by_cases hp1 : p 1 ∈ s ∩ Set.Ioo (0 : ℝ) Real.pi
      · by_cases hp2 : p 2 ∈ t ∩ Set.Ioo (-Real.pi) Real.pi
        · by_cases hcos : Real.cos (p 2) ≠ 0
          · have hpD : p ∈ D := ⟨hp0, hp1, hp2, hcos⟩
            rw [Set.indicator_of_mem hpD]
            simp [f0, f1, f2, hp0, hp1, hp2, abs_det_meridianConeJacobian,
              ENNReal.ofReal_mul, sq_nonneg, mul_comm]
          · have hcos0 : Real.cos (p 2) = 0 := not_ne_iff.mp hcos
            have hpD : p ∉ D := by
              intro hpD
              exact hcos hpD.2.2.2
            rw [Set.indicator_of_notMem hpD]
            simp [f0, f1, f2, hp0, hp1, hp2, hcos0]
        · have hpD : p ∉ D := by
            intro hpD
            exact hp2 hpD.2.2.1
          rw [Set.indicator_of_notMem hpD]
          simp [f0, f1, f2, hp0, hp1, hp2]
      · have hpD : p ∉ D := by
          intro hpD
          exact hp1 hpD.2.1
        rw [Set.indicator_of_notMem hpD]
        simp [f0, f1, f2, hp0, hp1]
    · have hpD : p ∉ D := by
        intro hpD
        exact hp0 hpD.1
      rw [Set.indicator_of_notMem hpD]
      simp [f0, f1, f2, hp0]
  have hf0int : ∫⁻ r, f0 r ∂volume = ENNReal.ofReal (1 / 3 : ℝ) := by
    simpa [f0] using radialSquareIndicator_lintegral
  have hf1int :
      ∫⁻ θ, f1 θ ∂volume =
        ENNReal.ofReal Real.pi * meridianLongitudeMeasure s := by
    simpa [f1, Set.indicator_indicator, hs, measurableSet_Ioo, Set.inter_assoc,
      Set.inter_left_comm, Set.inter_comm] using longitudeIndicator_lintegral_eq_pi_mul_apply s hs
  have hf2int :
      ∫⁻ φ, f2 φ ∂volume = 4 * meridianLatitudeMeasure t := by
    simpa [f2, Set.indicator_indicator, ht, measurableSet_Ioo, Set.inter_assoc,
      Set.inter_left_comm, Set.inter_comm] using latitudeWeightedIntegral_eq_four_mul_apply t ht
  have hball :
      volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) = ENNReal.ofReal (Real.pi * 4 / 3) := by
    simpa using EuclideanSpace.volume_ball_fin_three (x := (0 : (EuclideanSpace ℝ (Fin 3)))) (r := (1 : ℝ))
  have hconst :
      ENNReal.ofReal (1 / 3 : ℝ) * (ENNReal.ofReal Real.pi) * 4 =
        ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_mul]
    · congr 1
      ring_nf
    · positivity
    · positivity
  have hconeA_eq : volume coneA = volume coneA₀ := le_antisymm hcone_le hcone_ge
  rw [hconeA_eq, hconeA₀', hfactor, hf0int, hf1int, hf2int]
  calc
    ENNReal.ofReal (1 / 3 : ℝ) *
        (ENNReal.ofReal Real.pi * meridianLongitudeMeasure s) *
          (4 * meridianLatitudeMeasure t)
        = (ENNReal.ofReal (1 / 3 : ℝ) * ENNReal.ofReal Real.pi * 4) *
            meridianLongitudeMeasure s * meridianLatitudeMeasure t := by
              ac_rfl
    _ = ENNReal.ofReal (Real.pi * 4 / 3) * meridianLongitudeMeasure s *
          meridianLatitudeMeasure t := by
            rw [hconst]
    _ = volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) * meridianLongitudeMeasure s *
          meridianLatitudeMeasure t := by
            rw [hball]

/-- The canonical coordinate map sends measurable rectangles to the
expected product masses under the uniform surface law. -/
private theorem uniformUnitSphereThree_map_meridianCoordinates_apply_prod
    (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((uniformUnitSphereThree : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).map
        (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (meridianLongitude x, meridianLatitude x))
        (s ×ˢ t)
      = meridianLongitudeMeasure s * meridianLatitudeMeasure t := by
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
    (meridianLongitude x, meridianLatitude x) ∈ s ×ˢ t
  let ν : FiniteMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere, inferInstance⟩
  have hA : MeasurableSet A := by
    -- Proof comment: the rectangle preimage is measurable because the coordinate map is measurable.
    exact (hs.prod ht).preimage measurable_meridianCoordinates
  have hνmeasure_ne : ((ν : FiniteMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≠ 0 := by
    -- Proof comment: the spherical surface measure of a nontrivial Euclidean space is nonzero.
    simpa [ν] using (Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))))
  have hνne : ν ≠ 0 := by
    intro hν
    exact hνmeasure_ne (by simpa using congrArg (fun μ : FiniteMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) hν)
  have hmass :
      (ν.mass : ℝ≥0∞) = 3 * volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) := by
    -- Proof comment: the total spherical surface mass is `3` times the unit-ball volume.
    rw [FiniteMeasure.ennreal_mass]
    change ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) Set.univ =
      3 * volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1)
    simpa using (Measure.toSphere_apply_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))))
  have hnormalize :
      ((uniformUnitSphereThree : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
        ν.mass⁻¹ • ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
    -- Proof comment: the uniform surface law is the normalized spherical surface measure.
    simpa [uniformUnitSphereThree, ν] using (ν.toMeasure_normalize_eq_of_nonzero hνne)
  have hmass_ne_zero : ν.mass ≠ 0 := by
    -- Proof comment: the total spherical surface mass is the positive constant `3` times the unit
    -- ball volume in `ℝ^3`, so the finite measure itself is nonzero.
    exact fun hmass0 ↦ hνne ((MeasureTheory.FiniteMeasure.mass_zero_iff ν).mp hmass0)
  have hmass_lt_top : ν.mass < ∞ := by
    rw [FiniteMeasure.ennreal_mass]
    simpa using (show ((ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) Set.univ) < ∞ from measure_univ_lt_top)
  calc
    ((uniformUnitSphereThree : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).map
        (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (meridianLongitude x, meridianLatitude x))
        (s ×ˢ t)
        =
      ((uniformUnitSphereThree : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) A := by
          -- Proof comment: unfold the pushforward mass of the measurable rectangle into the mass
          -- of its coordinate preimage on the sphere.
          rw [Measure.map_apply measurable_meridianCoordinates (hs.prod ht)]
          rfl
    _ = ν.mass⁻¹ * ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere A) := by
          rw [hnormalize, Measure.smul_apply]
          simp [smul_eq_mul]
    _ = ν.mass⁻¹ * (3 * volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))) := by
          -- Proof comment: `toSphere_apply'` turns the spherical surface mass into the cone volume
          -- of the same rectangle in the ambient Euclidean space.
          rw [Measure.toSphere_apply' (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hA]
          simp
    _ =
      ν.mass⁻¹ *
        (3 *
          (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) * meridianLongitudeMeasure s *
            meridianLatitudeMeasure t)) := by
          rw [meridianRectangleCone_volume s t hs ht]
    _ =
      ν.mass⁻¹ *
        (ν.mass * (meridianLongitudeMeasure s * meridianLatitudeMeasure t)) := by
          rw [hmass]
          ac_rfl
    _ = meridianLongitudeMeasure s * meridianLatitudeMeasure t := by
          have hmass_ne_zero' : ((ν.mass : ℝ≥0∞) ≠ 0) := by
            exact_mod_cast hmass_ne_zero
          rw [← mul_assoc]
          have hcancel : (↑ν.mass⁻¹ : ℝ≥0∞) * ↑ν.mass = 1 := by
            exact_mod_cast inv_mul_cancel₀ hmass_ne_zero
          rw [hcancel, one_mul]

/-- The canonical coordinate pair of a uniform point on the sphere has
the product law `meridianLongitudeMeasure ⊗ meridianLatitudeMeasure`. -/
theorem uniformUnitSphereThree_map_meridianCoordinates :
    ((uniformUnitSphereThree : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).map
        (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (meridianLongitude x, meridianLatitude x))
      = meridianLongitudeMeasure.prod meridianLatitudeMeasure := by
  -- Proof comment: finite product measures are determined by their values on measurable rectangles.
  refine Measure.ext_prod ?_
  intro s t hs ht
  rw [Measure.prod_prod]
  exact uniformUnitSphereThree_map_meridianCoordinates_apply_prod s t hs ht

variable {Ω : Type u} [MeasurableSpace Ω]
variable (P : Measure Ω) (X : Ω → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (Θ Φ : Ω → ℝ)

/-- Once the coordinate pair agrees almost everywhere with the canonical
coordinates of `X`, its law is the product law from the uniform sphere measure. -/
private theorem hasLaw_meridianCoordinates_of_ae_eq
    (hX : HasLaw X uniformUnitSphereThree P)
    (hcoords : ∀ᵐ ω ∂P,
      (Θ ω, Φ ω) = (meridianLongitude (X ω), meridianLatitude (X ω))) :
    HasLaw (fun ω ↦ (Θ ω, Φ ω))
      (meridianLongitudeMeasure.prod meridianLatitudeMeasure) P := by
  -- The closed strip `[0, π] × [-π, π]` still carries duplicate
  -- parametrizations, so the stable transport statement is the direct a.e. equality with the
  -- canonical coordinate pair.
  -- Proof comment: package the canonical coordinates on `(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)`, compose with `hX`, and
  -- then transport the law across the given almost-everywhere equality.
  have hCanonical :
      HasLaw (fun ω ↦ (meridianLongitude (X ω), meridianLatitude (X ω)))
        (meridianLongitudeMeasure.prod meridianLatitudeMeasure) P := by
    let hSurfaceCoords :
        HasLaw (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (meridianLongitude x, meridianLatitude x))
          (meridianLongitudeMeasure.prod meridianLatitudeMeasure) uniformUnitSphereThree :=
      { aemeasurable :=
          by
            exact measurable_meridianCoordinates.aemeasurable
        map_eq := uniformUnitSphereThree_map_meridianCoordinates }
    exact hSurfaceCoords.comp hX
  exact hCanonical.congr hcoords

/-- The meridian longitude and signed latitude of a uniformly distributed unit-sphere point have
the product of the two meridian marginal laws. -/
theorem hasLaw_meridianCoordinates
    (hX : HasLaw X uniformUnitSphereThree P) :
    HasLaw (fun ω ↦ (meridianLongitude (X ω), meridianLatitude (X ω)))
      (meridianLongitudeMeasure.prod meridianLatitudeMeasure) P := by
  exact
    hasLaw_meridianCoordinates_of_ae_eq P X
      (meridianLongitude ∘ X) (meridianLatitude ∘ X) hX
      (Filter.Eventually.of_forall fun ω ↦ rfl)

-- Proof sketch: identify the joint law of `(Θ, Φ)` with the product of the longitude and
-- latitude measures, then use `ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd` with
-- the constant kernel having value `meridianLatitudeMeasure`.
private theorem condDistrib_latitude_given_longitude_of_pair_law
    (P : Measure Ω) (Θ Φ : Ω → ℝ)
    (hΘΦ : HasLaw (fun ω ↦ (Θ ω, Φ ω))
      (meridianLongitudeMeasure.prod meridianLatitudeMeasure) P) :
    let _ : IsFiniteMeasure P := hΘΦ.isFiniteMeasure
    condDistrib Φ Θ P =ᵐ[meridianLongitudeMeasure]
      Kernel.const ℝ meridianLatitudeMeasure := by
  -- Local instance justification (proof-local temporary data): the product law supplies finiteness of P for conditional-kernel uniqueness.
  letI : IsFiniteMeasure P := hΘΦ.isFiniteMeasure
  have hΘ :
      HasLaw Θ meridianLongitudeMeasure P :=
    let hfst : HasLaw Prod.fst meridianLongitudeMeasure
        (meridianLongitudeMeasure.prod meridianLatitudeMeasure) :=
      ⟨measurable_fst.aemeasurable, by
        rw [Measure.map_fst_prod]
        simp⟩
    by exact hfst.comp hΘΦ
  have hΦ : AEMeasurable Φ P := measurable_snd.comp_aemeasurable hΘΦ.aemeasurable
  have h :
      condDistrib Φ Θ P =ᵐ[P.map Θ]
        Kernel.const ℝ meridianLatitudeMeasure := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hΘ.aemeasurable hΦ ?_
    rw [hΘΦ.map_eq, hΘ.map_eq, Measure.compProd_const]
  simpa [hΘ.map_eq] using h

/-- For a uniformly distributed unit-sphere point, the conditional latitude kernel given meridian
longitude is the constant latitude-law kernel almost everywhere under the longitude law. -/
theorem condDistrib_meridianLatitude_given_longitude_ae_eq_const
    (hX : HasLaw X uniformUnitSphereThree P) :
    let _ : IsFiniteMeasure P := hX.isFiniteMeasure
    condDistrib (meridianLatitude ∘ X) (meridianLongitude ∘ X) P
      =ᵐ[meridianLongitudeMeasure]
      Kernel.const ℝ meridianLatitudeMeasure := by
  have hΘΦ :=
    hasLaw_meridianCoordinates P X hX
  exact
    condDistrib_latitude_given_longitude_of_pair_law
      P (meridianLongitude ∘ X) (meridianLatitude ∘ X) hΘΦ

/-- For a uniformly distributed unit-sphere point, the conditional latitude law has density `φ ↦
|cos φ| / 4` on `[-π, π]` for almost every meridian longitude under the longitude law. -/
theorem condDistrib_meridianLatitude_given_longitude_ae_eq
    (hX : HasLaw X uniformUnitSphereThree P) :
    let _ : IsFiniteMeasure P := hX.isFiniteMeasure
    ∀ᵐ θ ∂meridianLongitudeMeasure,
      condDistrib (meridianLatitude ∘ X) (meridianLongitude ∘ X) P θ =
        meridianLatitudeMeasure := by
  filter_upwards [condDistrib_meridianLatitude_given_longitude_ae_eq_const P X hX] with θ hθ
  simpa only [Kernel.const_apply] using hθ

-- Proof sketch: the same product-law description shows that the joint law also disintegrates over
-- the latitude coordinate with the constant kernel equal to the longitude law; then apply
-- a.e.-uniqueness of `ProbabilityTheory.condDistrib`.
private theorem condDistrib_longitude_given_latitude_of_pair_law
    (P : Measure Ω) (Θ Φ : Ω → ℝ)
    (hΘΦ : HasLaw (fun ω ↦ (Θ ω, Φ ω))
      (meridianLongitudeMeasure.prod meridianLatitudeMeasure) P) :
    let _ : IsFiniteMeasure P := hΘΦ.isFiniteMeasure
    condDistrib Θ Φ P =ᵐ[meridianLatitudeMeasure]
      Kernel.const ℝ meridianLongitudeMeasure := by
  -- Local instance justification (proof-local temporary data): the product law supplies finiteness of P for conditional-kernel uniqueness.
  letI : IsFiniteMeasure P := hΘΦ.isFiniteMeasure
  have hΦ :
      HasLaw Φ meridianLatitudeMeasure P :=
    let hsnd : HasLaw Prod.snd meridianLatitudeMeasure
        (meridianLongitudeMeasure.prod meridianLatitudeMeasure) :=
      ⟨measurable_snd.aemeasurable, by
        rw [Measure.map_snd_prod]
        simp⟩
    by exact hsnd.comp hΘΦ
  have hΘ : AEMeasurable Θ P := measurable_fst.comp_aemeasurable hΘΦ.aemeasurable
  have h :
      condDistrib Θ Φ P =ᵐ[P.map Φ]
        Kernel.const ℝ meridianLongitudeMeasure := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hΦ.aemeasurable hΘ ?_
    calc
      P.map (fun x ↦ (Φ x, Θ x))
          = (P.map (fun x ↦ (Θ x, Φ x))).map Prod.swap := by
            rw [show (fun x ↦ (Φ x, Θ x)) = Prod.swap ∘ fun x ↦ (Θ x, Φ x) by rfl]
            rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hΘΦ.aemeasurable]
      _ = (meridianLongitudeMeasure.prod meridianLatitudeMeasure).map Prod.swap := by
            rw [hΘΦ.map_eq]
      _ = meridianLatitudeMeasure.prod meridianLongitudeMeasure := by
            rw [Measure.prod_swap]
      _ = P.map Φ ⊗ₘ Kernel.const ℝ meridianLongitudeMeasure := by
            rw [hΦ.map_eq, Measure.compProd_const]
  simpa [hΦ.map_eq] using h

/-- For a uniformly distributed unit-sphere point, the conditional longitude kernel given signed
latitude is the constant longitude-law kernel almost everywhere under the latitude law. -/
theorem condDistrib_meridianLongitude_given_latitude_ae_eq_const
    (hX : HasLaw X uniformUnitSphereThree P) :
    let _ : IsFiniteMeasure P := hX.isFiniteMeasure
    condDistrib (meridianLongitude ∘ X) (meridianLatitude ∘ X) P
      =ᵐ[meridianLatitudeMeasure]
      Kernel.const ℝ meridianLongitudeMeasure := by
  have hΘΦ :=
    hasLaw_meridianCoordinates P X hX
  exact
    condDistrib_longitude_given_latitude_of_pair_law
      P (meridianLongitude ∘ X) (meridianLatitude ∘ X) hΘΦ

/-- For a uniformly distributed unit-sphere point, the conditional meridian longitude law is
uniform on `[0, π]` for almost every signed latitude under the latitude law. -/
theorem condDistrib_meridianLongitude_given_latitude_ae_eq
    (hX : HasLaw X uniformUnitSphereThree P) :
    let _ : IsFiniteMeasure P := hX.isFiniteMeasure
    ∀ᵐ φ ∂meridianLatitudeMeasure,
      condDistrib (meridianLongitude ∘ X) (meridianLatitude ∘ X) P φ =
        meridianLongitudeMeasure := by
  filter_upwards [condDistrib_meridianLongitude_given_latitude_ae_eq_const P X hX] with φ hφ
  simpa only [Kernel.const_apply] using hφ

end

end ProbabilityTheory
